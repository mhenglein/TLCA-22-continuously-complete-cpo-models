"""Check the TLCA 22 proof from standard Lean sources alone, in a fresh directory."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# Compile the restricted result before any full representation or compactness proofs.
ORDER = """Order Core Clock Syntax Substitution Parallel Diamond Head Witness
Weak Evaluate Context Web Cliques Graph Example
EtaWeb EtaGraph EtaModel EtaExample EtaSwap RigidPairs Rigid RigidOrder RigidClosed
RigidHom FiniteRange Glue FiniteControls
CubeCount CubeObstruction StepCodes CubeSplit WitnessCube Quantitative CubeControls
SevenLower SevenStage SevenArrow SevenFinite SevenTower SevenSection SevenLimit
SevenApply SevenRel SevenCode SevenLift SevenZero SevenRigid SevenBind SevenResult
SevenGround SevenMoves SevenProfile SevenExample SevenConsistency Seven
UniformStage UniformGround UniformLower UniformArrow UniformFinite UniformTower
UniformSection UniformLimit UniformApply UniformRel UniformCode UniformBind
UniformSound UniformLift UniformZero UniformRigid UniformResult UniformFace
UniformSupport UniformExchange UniformMoves UniformLabels UniformBase Uniform
SpectrumConflict SpectrumTable SpectrumEdges SpectrumPairs SpectrumGap
SpectrumSums SpectrumIncidence SpectrumSix SpectrumLink SpectrumThirty
Tagged TaggedOrder Tournament TournamentTable
LayerLocal LayerCounts LayerBound
EndpointTrace EndpointGroup EndpointCount EndpointWeights
EndpointFive EndpointLocal EndpointCharge EndpointBound
FamilyComplex FamilyExtract FamilyStage FamilyArrow FamilyFinite FamilyTower
FamilySection FamilyLimit FamilyApply FamilyRel FamilyCode FamilyBind
FamilyLift FamilyGround FamilyResult OmissionRank OmissionWinners
OmissionTwoBase OmissionTwoGuard OmissionTwoPairs OmissionTwoGood OmissionTwo OmissionTwoModels
OmissionTwoTree OmissionTwoTreeGuard OmissionTwoTreeOne
OmissionTwoTreeRoots OmissionTwoTreeAll OmissionTwoTreeAssignment
TraceBound OmissionGraph OmissionOrder TraceBoundAdaptive TraceBoundCover
PrivateFree PrivateBound LocalRank SharedOutputs PartnerBound FibreBound OmissionCost IncidenceCost Repricing OneExtra CommonCore BoundaryLift EntropyLoss
UpwardSelector IntervalCode
Machine Cone Tests Separation Joins Maximum Model Result""".split()
BASE = {"propext", "Quot.sound"}
CLASSICAL = BASE | {"Classical.choice"}
GROUPS = [
    (set(), """OmissionOrder.Group OmissionOrder.Test OmissionOrder.Cap OmissionOrder.Group.shrink
        OmissionOrder.Covered OmissionOrder.Plan OmissionOrder.Plan.tree OmissionOrder.Rows
        OmissionOrder.Ready OmissionOrder.Rows.ready"""),
    (BASE, """OmissionOrder.Ready.split OmissionOrder.read_tree OmissionOrder.Plan.first"""),
    (CLASSICAL, """OmissionOrder.erase_groups OmissionOrder.terminal OmissionOrder.scan
        OmissionOrder.ordered OmissionOrder.forced OmissionOrder.test_of_unique
        OmissionOrder.test_of_rules OmissionOrder.bound OmissionOrder.first_label"""),
    (set(), """OmissionTwo.Tree OmissionTwo.Tree.lift OmissionTwo.Tree.weaken OmissionTwo.Tree.mono
        OmissionTwo.Trees OmissionTwo.Stops.swap OmissionTwo.EveryPair OmissionTwo.EveryPair.drop
        OmissionTwo.Hit OmissionTwo.hit_up OmissionTwo.Marked OmissionTwo.hit_marked OmissionTwo.triple
        OmissionTwo.tri_sub OmissionTwo.Unique OmissionTwo.Unique.drop OmissionTwo.With
        OmissionTwo.Dead OmissionTwo.Viable OmissionTwo.Rooted OmissionTwo.Trio
        OmissionTwo.Tree.witness"""),
    (CLASSICAL, """OmissionTwo.Tree.place OmissionTwo.Tree.absent OmissionTwo.Tree.split OmissionTwo.Tree.count
        OmissionTwo.Tree.fill OmissionTwo.Stops.full OmissionTwo.Stops.missing OmissionTwo.tree_guarded
        OmissionTwo.visible_tree OmissionTwo.tree_restricted OmissionTwo.EveryPair.project
        OmissionTwo.EveryPair.lift OmissionTwo.projected_missing OmissionTwo.one_guard
        OmissionTwo.marked_guard OmissionTwo.either_hit OmissionTwo.Dead.viable OmissionTwo.must_win
        OmissionTwo.still_bad OmissionTwo.disjoint_roots OmissionTwo.rooted_step OmissionTwo.Trio.eq
        OmissionTwo.picked OmissionTwo.thin_unique OmissionTwo.Valid.thin_valid OmissionTwo.no_partner
        OmissionTwo.one_viable OmissionTwo.trees_step OmissionTwo.trees_all OmissionTwo.forced
        OmissionTwo.available OmissionTwo.dead_roots OmissionTwo.third_root OmissionTwo.negative
        OmissionTwo.member OmissionTwo.branches OmissionTwo.Enough OmissionTwo.old_row
        OmissionTwo.enough_of_root OmissionTwo.one_label OmissionTwo.among_three"""),
    (BASE, """OmissionTwo.Anchors.swap OmissionTwo.tri12 OmissionTwo.tri23 OmissionTwo.Dead.outside
        OmissionTwo.ask_all OmissionTwo.Unique.zero"""),
    ({"propext"}, """OmissionTwo.triple_size"""),
    ({"Classical.choice"}, """OmissionTwo.Pick OmissionTwo.Pick.unique OmissionTwo.thin OmissionTwo.Valid.thin_sub"""),
    ({"propext", "Classical.choice"}, """OmissionTwo.With.keep"""),
    (set(), """OmissionTwo.On OmissionTwo.incl OmissionTwo.one OmissionTwo.pair OmissionTwo.add
        OmissionTwo.cut OmissionTwo.pos OmissionTwo.Zero OmissionTwo.Eligible OmissionTwo.Up
        OmissionTwo.Valid OmissionTwo.pair_sub OmissionTwo.add_sub OmissionTwo.into_add
        OmissionTwo.eligible_up OmissionTwo.Valid.restrict OmissionTwo.Valid.lost
        OmissionTwo.Valid.miss_pair OmissionTwo.Valid.empty_one OmissionTwo.Many OmissionTwo.Plain
        OmissionTwo.Many.weaken OmissionTwo.Many.start OmissionTwo.Basic OmissionTwo.Pairs
        OmissionTwo.Anchors OmissionTwo.Ready OmissionTwo.Demand OmissionTwo.demand_up
        OmissionTwo.win_fires OmissionTwo.Stops OmissionTwo.reset OmissionTwo.Incident
        OmissionTwo.TwoIn OmissionTwo.Visible OmissionTwo.twoIn_up OmissionTwo.twoIn_pair
        OmissionTwo.other OmissionTwo.Largest OmissionTwo.Alternative OmissionTwo.pad
        OmissionTwo.padded"""),
    (BASE, """OmissionTwo.pair_flip OmissionTwo.partition OmissionTwo.Many.fromPos OmissionTwo.Stops.vanish
        OmissionTwo.same OmissionTwo.from_alternative"""),
    (CLASSICAL, """OmissionTwo.Valid.project OmissionTwo.Valid.back OmissionTwo.Valid.lift OmissionTwo.Many.two
        OmissionTwo.Many.split OmissionTwo.outside OmissionTwo.demand_pairs OmissionTwo.reanchor
        OmissionTwo.swap_in OmissionTwo.two_away OmissionTwo.Stops.reset_valid OmissionTwo.Stops.finish
        OmissionTwo.guarded OmissionTwo.Beat.asym OmissionTwo.play OmissionTwo.visible_bound
        OmissionTwo.inactive_edge OmissionTwo.Bad.unique OmissionTwo.no_deletion OmissionTwo.restricted
        OmissionTwo.other_other OmissionTwo.Good.larger OmissionTwo.Safe.unique OmissionTwo.victim
        OmissionTwo.good_side OmissionTwo.two_lost OmissionTwo.repair OmissionTwo.safe_side
        OmissionTwo.power OmissionTwo.half OmissionTwo.next OmissionTwo.complete OmissionTwo.all_sizes
        OmissionTwo.dichotomy OmissionTwo.bound OmissionTwo.valid_pad OmissionTwo.assignment
        OmissionTwo.large OmissionTwo.obstruction"""),
    ({"propext"}, """OmissionTwo.On.down OmissionTwo.On.with"""),
    ({"Classical.choice"}, """OmissionTwo.Beat OmissionTwo.Beat.kept OmissionTwo.Beat.force OmissionTwo.Active
        OmissionTwo.Bad OmissionTwo.HasBad OmissionTwo.Removable OmissionTwo.Good OmissionTwo.Safe
        OmissionTwo.Safe.on OmissionTwo.across"""),
    (set(), "OmissionRank.Short OmissionRank.Proposed"),
    (BASE, """OmissionRank.skeleton OmissionRank.Bound OmissionRank.AllRanks
        OmissionRank.Uncovered OmissionRank.minimum_le OmissionRank.gap"""),
    (CLASSICAL, """OmissionRank.shortest OmissionRank.upper
        OmissionRank.classify_minimum OmissionRank.classify OmissionRank.contains
        OmissionRank.contains_iff OmissionRank.insert OmissionRank.positive
        OmissionRank.partition OmissionRank.all_omit_less OmissionRank.OneLabel
        OmissionRank.initial OmissionRank.sufficient OmissionRank.between
        OmissionRank.counterexample OmissionRank.iff_models OmissionRank.iff_algebras"""),
    (set(), """OmissionWinners.Size OmissionWinners.Table OmissionWinners.live
        OmissionWinners.live.sub OmissionWinners.Single OmissionWinners.size_of_list
        OmissionWinners.Rule OmissionWinners.Slot OmissionWinners.Label
        OmissionWinners.pairs OmissionWinners.slots OmissionWinners.base
        OmissionWinners.ground OmissionWinners.trace OmissionWinners.UsesFresh
        OmissionWinners.Tag OmissionWinners.Correct OmissionWinners.Full
        OmissionWinners.join OmissionWinners.combine"""),
    ({"propext"}, """OmissionWinners.pairs_length OmissionWinners.base_size
        OmissionWinners.ground_size"""),
    (BASE, """OmissionWinners.map_distinct OmissionWinners.pairs_mem
        OmissionWinners.pairs_nd OmissionWinners.slot_mem OmissionWinners.ground_mem
        OmissionWinners.ground_nd OmissionWinners.tuples OmissionWinners.bernoulli"""),
    (CLASSICAL, """OmissionWinners.listed OmissionWinners.live_some
        OmissionWinners.column OmissionWinners.column_has OmissionWinners.of_all
        OmissionWinners.old OmissionWinners.old_cover OmissionWinners.old_wins
        OmissionWinners.choose OmissionWinners.encode OmissionWinners.correct
        OmissionWinners.no_dummy OmissionWinners.only_old OmissionWinners.decode
        OmissionWinners.proper_rows OmissionWinners.all_rows
        OmissionWinners.combine_live OmissionWinners.encode_cover
        OmissionWinners.negligible OmissionWinners.count_rule
        OmissionWinners.all_of_single OmissionWinners.iff_all OmissionWinners.iff_algebras"""),
    (set(), """Family.Subset"""),
    (BASE, """Family.blank Family.atom Family.Complex Family.Complex.Input
        Family.Complex.empty Family.Complex.point Family.Complex.Assignment
        Family.Complex.Fits Family.Complex.Minimum Family.Complex.Admissible
        Family.Tests Family.Keeps Family.Stage Family.Criterion Family.Rules
        Family.Arrow Family.Arrow.ext Family.Arrow.const Family.Arrow.tests Family.Map
        Family.Complex.Admissible.map Family.Link Family.Meaning Family.Rules.body
        Family.Rules.body_cont Family.Rules.body_keep Family.Cell Family.Cell.bc
        Family.Cell.test Family.Cell.put Family.Cell.transfer Family.Cell.mono
        Family.Cell.breaks"""),
    (CLASSICAL, """Family.Complex.hasMinimum Family.Complex.noTwo Family.Complex.read
        Family.Complex.fromFailure Family.Data.label Family.Data.input
        Family.Data.faces Family.Data.unbounded Family.Data.upper Family.Data.active
        Family.Data.stabilize Family.Data.pack Family.Data.lower Family.extract
        Family.Arrow.bc Family.Arrow.finite Family.Stage.next Family.maximum
        Family.conjugate Family.Link.base Family.Link.next Family.stage Family.El
        Family.link Family.up Family.dn Family.act Family.cancel Family.cut
        Family.down_app Family.up_app Family.Point Family.Point.ext Family.Point.step
        Family.embed Family.split Family.tail Family.adj Family.embMono Family.sameEmb
        Family.approx Family.sub Family.increases Family.recovers Family.coordinate
        Family.direct Family.attained Family.compact Family.approxDir Family.algebraic
        Family.coordinateJoin Family.bottom Family.least Family.scott Family.eval
        Family.evalMono Family.evalStep Family.evalDir Family.applyAt Family.evalLim
        Family.applyMono Family.prefixEq Family.onInput Family.onFunction
        Family.reflects Family.extensional Family.approxApp Family.tests
        Family.embedRel Family.appRel Family.rowRel Family.restrict Family.commute
        Family.code Family.finiteEval Family.beta Family.criterion Family.rules
        Family.Rules.code Family.Rules.code_app Family.Rules.code_mono
        Family.Rules.code_eq Family.Rules.abstraction Family.Rules.abstraction_app
        Family.Rules.absMono Family.Rules.properCode Family.Rules.absMeaning
        Family.Rules.meaning Family.Rules.interp Family.root Family.atRoot
        Family.groundMap Family.groundCont Family.groundAt Family.groundCode
        Family.Cell.finite Family.Cell.base Family.allBounded Family.small
        Family.Domain Family.model Family.sound Family.missing Family.threshold
        Family.realize Family.two Family.nontrivial Family.classification
        Family.modelClassification"""),
    (set(), """Spectrum.binSum Spectrum.allowance Spectrum.Reduced.Rich Spectrum.Reduced.Short"""),
    (BASE, """Spectrum.Reduced.supportAt"""),
    ({"propext"}, """Spectrum.sumTimes"""),
    (CLASSICAL, """Spectrum.traceCount Spectrum.Reduced.support Spectrum.Reduced.holes
        Spectrum.Reduced.holeCount Spectrum.Reduced.holeBound Spectrum.Reduced.Trace
        Spectrum.Reduced.fullTrace Spectrum.Reduced.Rich.fourth Spectrum.Reduced.Rich.first
        Spectrum.Reduced.traceSub Spectrum.Reduced.Rich.second Spectrum.Reduced.Rich.groups
        Spectrum.Reduced.Rich.rankSix Spectrum.Reduced.cost Spectrum.Reduced.endpoints
        Spectrum.Reduced.payment Spectrum.Reduced.paymentSum Spectrum.Reduced.pairSize
        Spectrum.Reduced.endpointLe Spectrum.Reduced.pairTwo Spectrum.Reduced.sparse
        Spectrum.Reduced.weighted Spectrum.Reduced.costs Spectrum.fiveEstimate
        Spectrum.Reduced.coverShort Spectrum.Reduced.richFive Spectrum.Reduced.interiorWeight
        Spectrum.Reduced.fiveCounts Spectrum.Reduced.Mark Spectrum.Reduced.chooseAbove
        Spectrum.Reduced.markedCounts Spectrum.Reduced.marks Spectrum.Reduced.fee
        Spectrum.Reduced.charges Spectrum.Reduced.paidLayers Spectrum.endpointEstimate
        Spectrum.Reduced.endpointsBound Spectrum.endpointWindow Spectrum.throughFiftySix
        Spectrum.gapFiftySix"""),
    (set(), "Spectrum.Reduced.Layer"),
    (BASE, """Spectrum.Reduced.pairInside Spectrum.Reduced.pairLayer
        Spectrum.Reduced.liftLayer"""),
    (CLASSICAL, """Spectrum.localBounds Spectrum.Reduced.layer Spectrum.Reduced.above
        Spectrum.Reduced.localCounts Spectrum.Reduced.layerDisjoint Spectrum.Reduced.layerCounts
        Spectrum.layerEstimate Spectrum.Reduced.sixLayers Spectrum.sixLayers
        Spectrum.throughFiftyThree Spectrum.gapFiftyThree"""),
    (set(), """Spectrum.Tournament.Games Spectrum.Tournament.Games.Good
        Spectrum.Tournament.pair"""),
    (CLASSICAL, """Spectrum.Tournament.Games.eitherSide Spectrum.Tournament.Games.recover
        Spectrum.Tournament.Games.bound Spectrum.Tournament.half Spectrum.Table.oneMore
        Spectrum.Reduced.window Spectrum.window Spectrum.sixWindow"""),
    (CLASSICAL, """Spectrum.leastSize Spectrum.shortest Spectrum.conflict
        Spectrum.Conflict.cube Spectrum.reduceSub Spectrum.reduce
        Spectrum.Conflict.table Spectrum.Reduced.miss Spectrum.Reduced.tight
        Spectrum.Reduced.anti Spectrum.Reduced.away Spectrum.Reduced.fresh
        Spectrum.Reduced.edges Spectrum.Reduced.pair Spectrum.Reduced.extra
        Spectrum.Reduced.fourPairs Spectrum.Reduced.fifteen
        Spectrum.Conflict.lower Spectrum.throughFourteen
        Spectrum.throughFourteenModel Spectrum.gap Spectrum.sharp Spectrum.one
        Spectrum.select Spectrum.selected Spectrum.selectedND Spectrum.card
        Spectrum.hits Spectrum.uniqueCover Spectrum.complement
        Spectrum.Reduced.pairs Spectrum.Reduced.cap Spectrum.Reduced.pairCap
        Spectrum.Reduced.through Spectrum.Reduced.pairCount Spectrum.Reduced.arc
        Spectrum.Reduced.arcsEven Spectrum.Reduced.arcsBound
        Spectrum.Reduced.six Spectrum.Reduced.linkPairs
        Spectrum.Reduced.interior Spectrum.Reduced.link
        Spectrum.Reduced.localTen Spectrum.Reduced.disjoint
        Spectrum.Reduced.incidences Spectrum.Reduced.thirtyOne
        Spectrum.Conflict.five Spectrum.throughThirty Spectrum.gapThirty
        Spectrum.sharpThirty Tagged.rigidExamples"""),
    (set(), """Spectrum.Local Spectrum.Reduced.outside Spectrum.Reduced.Middle
        Spectrum.First Spectrum.tot Spectrum.Reduced.PairAt
        Spectrum.Reduced.PairOut Spectrum.Reduced.Inside Tagged.eval
        Tagged.update Tagged.abs Tagged.v Tagged.bBody Tagged.bTerm Tagged.aBody
        Tagged.aTerm Tagged.B Tagged.A Tagged.I Tagged.e Tagged.laws
        Tagged.copies Tagged.continuous Tagged.ProperCopies"""),
    (BASE, """Spectrum.injectiveList Spectrum.sumPlus Spectrum.swap Spectrum.parity
        Spectrum.Reduced.flip Spectrum.estimate"""),
    ({"propext"}, """Spectrum.sumLe Spectrum.sumEq Spectrum.sumFixed Spectrum.sumLo
        Spectrum.sumHi Tagged.abs_spec Tagged.B_law Tagged.A_law Tagged.I_law
        Tagged.e_app Tagged.e_tag Tagged.e_payload Tagged.e_row_surjective
        Tagged.e_surjective Tagged.e_inj Tagged.e_injective
        Tagged.e_at_injective Tagged.e_disjoint Tagged.e_avoids_constant
        Tagged.notK Tagged.proper Tagged.recovers Tagged.productOrder
        Tagged.avoidsBottom Tagged.ordered"""),
    (set(), """Uniform.Proper Uniform.Strong Uniform.powTwo Uniform.boundedJoin
        Uniform.localBound Uniform.Proper.map Uniform.above Uniform.chain
        Uniform.Rules.body_cont Uniform.Rules.body_keep Uniform.renameVal
        Uniform.Sharp"""),
    (BASE, """Uniform.Ground.ext Uniform.Ground.least Uniform.Ground.atom_le
        Uniform.Ground.atom_inj Uniform.Ground.frame Uniform.across
        Uniform.shiftVal Uniform.substVal Uniform.betaVal Uniform.sound
        Uniform.Ground.splitFace Uniform.Ground.changeFace
        Uniform.Ground.changeMono Uniform.Ground.changeBelow
        Uniform.Ground.changeZero Uniform.Ground.changeAtom
        Uniform.Ground.changeRange Uniform.Ground.noLast
        Uniform.Ground.changeFails Uniform.Ground.move_mono
        Uniform.Ground.atom_face Uniform.Ground.move_atom_a
        Uniform.Ground.move_atom_of_ne_a Uniform.Ground.move_pres
        Uniform.Ground.Reaches Uniform.Ground.proper_ground
        Uniform.Ground.bc_ground"""),
    (CLASSICAL, """Uniform.readOutput Uniform.realized Uniform.lowerBound
        Uniform.keepsSmall Uniform.through Uniform.Arrow.finite
        Uniform.Stage.next Uniform.maximum Uniform.Link.base
        Uniform.Link.next Uniform.stage Uniform.cancel Uniform.cut
        Uniform.down_app Uniform.up_app Uniform.Z Uniform.moveZ
        Uniform.Point.ext Uniform.Point.step Uniform.split Uniform.tail
        Uniform.adj Uniform.embMono Uniform.sameEmb Uniform.sub
        Uniform.increases Uniform.recovers Uniform.coordinate Uniform.direct
        Uniform.attained Uniform.compact Uniform.approxDir Uniform.algebraic
        Uniform.coordinateJoin Uniform.least Uniform.coherent
        Uniform.evalMono Uniform.evalStep Uniform.evalDir Uniform.evalLim
        Uniform.applyMono Uniform.prefixEq Uniform.onInput
        Uniform.onFunction Uniform.reflects Uniform.extensional
        Uniform.approxApp Uniform.tests Uniform.embedRel Uniform.appRel
        Uniform.rowRel Uniform.embedZ Uniform.safeApp Uniform.safeLam
        Uniform.restrict Uniform.commute Uniform.code Uniform.finiteEval
        Uniform.beta Uniform.criterion Uniform.rules Uniform.atRoot
        Uniform.groundCont Uniform.groundAt Uniform.groundCode Uniform.small
        Uniform.twoValues Uniform.missing Uniform.represented
        Uniform.exactValues Uniform.sameRange Uniform.safeAgree
        Uniform.goodBelow Uniform.nontrivial Uniform.rootZero Uniform.ofZero
        Uniform.rootInj Uniform.rootOrd Uniform.detects Uniform.Auto.zero
        Uniform.Auto.fixesBottom Uniform.Auto.order Uniform.Auto.fixesRoot
        Uniform.Auto.groundProjection Uniform.Auto.fixesApprox
        Uniform.Auto.rigid Uniform.binary Uniform.surjRigid
        Uniform.closedAgree Uniform.exactCoherence Uniform.missingUnbounded
        Uniform.comparisonSize Uniform.sharp Uniform.Ground.changeSize
        Uniform.Ground.supportStrong Uniform.Ground.exchangeMono
        Uniform.Ground.exchangePres Uniform.Ground.exchange
        Uniform.Ground.reachesOrder Uniform.Ground.reachIff
        Uniform.Ground.rigid Uniform.Ground.lower_ground
        Uniform.Ground.finite_ground Uniform.Ground.tests
        Uniform.Ground.base Uniform.Ground.data Uniform.model
        Uniform.separation Uniform.inhabited Uniform.threshold Uniform.three
        Uniform.seven Uniform.fifteen"""),
    ({"Quot.sound"}, """Uniform.Arrow.ext Uniform.Arrow.tests"""),
    ({"Classical.choice", "Quot.sound"}, """Uniform.Arrow.join Uniform.Arrow.bc Uniform.Arrow.strong
        Uniform.Rules.absMeaning Uniform.Rules.interp Uniform.Rules.closed"""),
    ({"propext"}, """Uniform.chainDir Uniform.Ground.swap_eq_a_iff
        Uniform.Ground.swap_eq_b_iff Uniform.Ground.swap_involutive
        Uniform.Ground.swap_injective Uniform.Ground.swap_eq_other_iff
        Uniform.Ground.move_miss Uniform.Ground.frame_swap"""),
    ({"Classical.choice"}, """Uniform.Rules.code_app Uniform.Rules.code_mono Uniform.Rules.code_eq
        Uniform.Rules.abstraction_app Uniform.Rules.absMono
        Uniform.Rules.properCode"""),
    ({"propext"}, """Seven.distinct Seven.localBound Seven.groundTests
        Seven.Ground.thirdMono Seven.Ground.badMono Seven.Ground.badSmall"""),
    (CLASSICAL, """Seven.seven Seven.keepsSix Seven.throughSix
        Seven.Arrow.join Seven.Arrow.bc Seven.Arrow.strong
        Seven.Arrow.finite Seven.Stage.next Seven.maximum
        Seven.Link.base Seven.Link.next Seven.cancel
        Seven.cut Seven.down_app Seven.up_app
        Seven.moveZ Seven.split Seven.tail
        Seven.adj Seven.sameEmb Seven.recovers
        Seven.direct Seven.attained Seven.compact
        Seven.algebraic Seven.coordinateJoin Seven.scott
        Seven.coherent Seven.evalStep Seven.evalLim
        Seven.onInput Seven.onFunction Seven.reflects
        Seven.extensional Seven.approxApp Seven.pairOfCoordinates
        Seven.embedRel Seven.appRel Seven.rowRel
        Seven.embedZ Seven.safeApp Seven.safeLam
        Seven.commute Seven.finiteEval Seven.beta
        Seven.criterion Seven.rules Seven.small
        Seven.Rules.substVal Seven.Rules.sound Seven.groundCont
        Seven.groundCode Seven.missing Seven.represented
        Seven.sevenValues Seven.sameRange Seven.safeAgree
        Seven.goodBelow Seven.nontrivial Seven.rootZero
        Seven.ofZero Seven.detects Seven.Auto.fixesBottom
        Seven.Auto.order Seven.Auto.fixesRoot Seven.Auto.groundProjection
        Seven.Auto.fixesApprox Seven.Auto.rigid Seven.surjRigid
        Seven.notTwo Seven.closedAgree Seven.missingUnbounded
        Seven.comparisonSize Seven.sharp Seven.Ground.exchange
        Seven.Ground.bc Seven.Ground.strong Seven.ground
        Seven.exGround Seven.model Seven.separation
        Seven.inhabited Seven.precise Seven.rigid"""),
    (set(), """Seven.together Seven.Ground.same Seven.joint"""),
    ({"Quot.sound"}, """Seven.Arrow.ext Seven.Arrow.tests"""),
    ({"Classical.choice"}, """Seven.Rules.code_mono Seven.Rules.pair_code Seven.Rules.interp
        Seven.Rules.closed"""),
    ({"Classical.choice", "propext"}, """Seven.Rules.eta"""),
    (BASE, """Seven.Ground.firstKeep Seven.Ground.secondKeep Seven.Ground.thirdKeep
        Seven.Ground.goodKeep Seven.Ground.badFails Seven.Ground.profile
        Seven.Ground.fourFixed Seven.Ground.fixed"""),
    (set(), """WitnessCube.compose WitnessCube.Face.existsJoin
        WitnessCube.fewer"""),
    (BASE, """WitnessCube.Cube.ext WitnessCube.transferCont
        WitnessCube.missingAt WitnessCube.pairJoin
        WitnessCube.finiteCompact WitnessCube.pointScott"""),
    ({"Classical.choice"}, """WitnessCube.Face.embedJoin WitnessCube.Face.inc"""),
    (CLASSICAL, """WitnessCube.finiteObstruction WitnessCube.minimize
        WitnessCube.binary WitnessCube.Step.fires
        WitnessCube.Step.le WitnessCube.Step.compact
        WitnessCube.dominates WitnessCube.ofUpper
        WitnessCube.rowBound WitnessCube.boundedMaps
        WitnessCube.enumerate WitnessCube.Face.projectCont
        WitnessCube.Face.split WitnessCube.Face.embedCont
        WitnessCube.transferSize WitnessCube.triggers
        WitnessCube.fromList WitnessCube.finiteWitness
        WitnessCube.boundedWitness WitnessCube.quantitative
        WitnessCube.quantitativeModel WitnessCube.finiteComplete
        WitnessCube.cubeCriterion WitnessCube.pairCoherent
        WitnessCube.sharpTwo"""),
    (CLASSICAL, """FiniteRange.count FiniteRange.above FiniteRange.attained
        FiniteRange.post FiniteRange.cut FiniteRange.removeCont
        FiniteRange.removeSmaller FiniteRange.selectCont FiniteRange.selectSize
        FiniteRange.combine FiniteRange.six FiniteRange.ofReflection
        FiniteRange.two FiniteRange.twoInsufficient constant_of_collision
        injective_of_nonconstant
        Eta.Rigid.surjective_application_endomorphism
        Eta.Rigid.bottom_idempotent
        Eta.Rigid.bottom_constant_hom
        Eta.Rigid.bottom_constant_not_injective"""),
    (set(), "constant_application_hom constant_not_injective"),
    (CLASSICAL, """noBeta noBetaEta noExtensional pointed Model.equation
        Model.code_mono Model.binary Model.bridge Kit.greatest Kit.floor Kit.leastBound
        Kit.sequenceInf Kit.stops Kit.separate Core.Clock.limit Interpretation.counter
        Tm.contextCollapse Tm.greatestSmallBelow Tm.collapseOfMeet Tm.collapseOfTests
        Web.binary Web.collapse Web.both Web.minimum Web.separation
        Eta.binary Eta.collapse Eta.both Eta.strict Eta.minimum Eta.separation
        Eta.Rigid.zeros Eta.Rigid.Auto.marks Eta.Rigid.Auto.empty Eta.Rigid.detects
        Eta.Rigid.Auto.order Eta.Rigid.Auto.basis Eta.Rigid.Auto.token Eta.Rigid.rigid
        Eta.Rigid.range Eta.Rigid.comparison Eta.Rigid.separation"""),
    (BASE, """distinct distinctBeta Tm.infinite Tm.separation Tm.diamond
        Tm.reflects Tm.normalPair Tm.cancelHead Tm.keepsSyntax exclude
        Web.criterion Web.interp Web.ordered Web.orderedAbs Web.selectorMeet
        Web.graphApp Web.graphCont Web.bounded Web.rowPreserves Web.collect
        Web.forbidden Web.missing Web.automorphism Web.twoValues Web.duplicate
        Web.values Web.selectors Web.joint
        Eta.weakR Eta.weakCo Eta.joint Eta.graphApp Eta.appGraph
        Eta.reflect Eta.extensional Eta.criterion Eta.graphCont Eta.interp
        Eta.eta Eta.ordered Eta.selectorMeet Eta.bounded Eta.sound
        Eta.constant Eta.ab Eta.ac Eta.values Eta.missing
        Eta.twoValues Eta.selectors Eta.exchange Eta.permCo Eta.permGood
        Eta.permEnt Eta.flipLetter Eta.automorphism Eta.equivariant Eta.fixes
        Eta.movesB Eta.unnamed Eta.keepBelow Eta.keepRow Eta.sameObservations
        Eta.Rigid.maximal Eta.Rigid.pairs Eta.Rigid.probe Eta.Rigid.monochrome
        Eta.Rigid.good Eta.Rigid.paintEnt Eta.Rigid.transport Eta.Rigid.noLabel
        Eta.Rigid.belowInput Eta.Rigid.represented Eta.Rigid.orderOnly"""),
    ({"propext"}, """Tm.T_closed Tm.baseScoped Core.rowLimit Interpretation.lower
        Interpretation.ofMeet Interpretation.greatestOfBridge Eta.Rigid.orderSymmetry"""),
    (set(), "singleton free underBinder etaFree Eta.peel"),
]
ROOTS = {"Independent." + name: axioms for axioms, names in GROUPS for name in names.split()}
ROOTS.update({
    "OmissionGraph.ArcFree": set(),
    "OmissionGraph.Live": set(),
    "OmissionGraph.Forced": set(),
    "OmissionGraph.Forced.lift": set(),
    "OmissionGraph.Guard": set(),
    "OmissionGraph.fixAt": set(),
    "OmissionGraph.ArcFree.drop": set(),
    "OmissionGraph.ArcFree.extend": {"propext"},
    "OmissionGraph.Forced.place": CLASSICAL,
    "OmissionGraph.guarded": CLASSICAL,
    "OmissionGraph.forced": CLASSICAL,
    "OmissionGraph.Rows": set(),
    "OmissionGraph.Enough": set(),
    "OmissionGraph.Rows.enough": set(),
    "OmissionGraph.Enough.split": BASE,
    "OmissionGraph.Forced.read": BASE,
    "OmissionGraph.bound": CLASSICAL,
    "OmissionGraph.oneLabel": CLASSICAL,
    "TraceBound.valid": {"propext"},
    "TraceBound.obstruction": {"propext"},
    "TraceBound.split": {"propext"},
    "TraceBound.count": CLASSICAL,
    "TraceBound.treeCount": BASE,
    "Adaptive.oneExtra": CLASSICAL,
    "Adaptive.Tree.cover": {"propext"},
    "Adaptive.oneExtraCount": CLASSICAL,
    "PrivateFree.Table": set(),
    "PrivateFree.Cover": set(),
    "PrivateFree.Free": set(),
    "PrivateFree.traces": {"propext"},
    "PrivateFree.positive": BASE,
    "PrivateFree.step": CLASSICAL,
    "PrivateBound.Profile": set(),
    "PrivateBound.sixty": BASE,
    "PrivateBound.boundary": set(),
    "LocalRank.Bound": set(),
    "LocalRank.Last": set(),
    "LocalRank.shorten": CLASSICAL,
    "LocalRank.coatom": set(),
    "LocalRank.raiseRow": CLASSICAL,
    "LocalRank.complete": CLASSICAL,
    "LocalRank.admissible": CLASSICAL,
    "LocalRank.interior": CLASSICAL,
    "LocalRank.repetition": CLASSICAL,
    "SharedOutputs.Omissions.Simultaneous": set(),
    "SharedOutputs.Omissions.Varies": set(),
    "SharedOutputs.Omissions.last": CLASSICAL,
    "SharedOutputs.Omissions.two": CLASSICAL,
    "SharedOutputs.Omissions.binary": set(),
    "SharedOutputs.Omissions.controls": set(),
    "SharedOutputs.regular": CLASSICAL,
    "SharedOutputs.clash": BASE,
    "PartnerBound.Low": set(),
    "PartnerBound.four": set(),
    "PartnerBound.seven": CLASSICAL,
    "PartnerBound.controls": set(),
    "PartnerBound.scale": set(),
    "PartnerBound.row": set(),
    "PartnerBound.costs": set(),
    "PartnerBound.exactDiv": BASE,
    "PartnerBound.margin": BASE,
    "PartnerBound.count": BASE,
    "FibreBound.Fits": set(),
    "FibreBound.Private": set(),
    "FibreBound.partition": {"Classical.choice"},
    "FibreBound.parts": CLASSICAL,
    "FibreBound.present": CLASSICAL,
    "FibreBound.omissions": CLASSICAL,
    "FibreBound.project": CLASSICAL,
    "FibreBound.lower": CLASSICAL,
    "FibreBound.singleton": CLASSICAL,
    "FibreBound.partialPart": CLASSICAL,
    "OmissionCost.scale": set(),
    "OmissionCost.outer": set(),
    "OmissionCost.inner": set(),
    "OmissionCost.six": set(),
    "OmissionCost.lifted": set(),
    "OmissionCost.large": set(),
    "OmissionCost.costs": set(),
    "OmissionCost.passes": set(),
    "OmissionCost.margins": set(),
    "OmissionCost.gap": BASE,
    "OmissionCost.count": BASE,
    "OmissionCost.control": set(),
    "IncidenceCost.Used": set(),
    "IncidenceCost.excluded": BASE,
    "IncidenceCost.Exclusive": set(),
    "IncidenceCost.saturated": CLASSICAL,
    "IncidenceCost.endpoints": BASE,
    "IncidenceCost.identityRow": CLASSICAL,
    "IncidenceCost.identityTable": CLASSICAL,
    "IncidenceCost.tight": CLASSICAL,
    "IncidenceCost.scale": set(),
    "IncidenceCost.price": set(),
    "IncidenceCost.endpoint": set(),
    "IncidenceCost.valid": set(),
    "IncidenceCost.inner": set(),
    "IncidenceCost.six": set(),
    "IncidenceCost.lifted": set(),
    "IncidenceCost.large": set(),
    "IncidenceCost.costs": set(),
    "IncidenceCost.passes": set(),
    "IncidenceCost.margins": set(),
    "IncidenceCost.checked": BASE,
    "IncidenceCost.count": BASE,
    "IncidenceCost.control": CLASSICAL,
    "Repricing.outside": CLASSICAL,
    "Repricing.two": CLASSICAL,
    "Repricing.Index": set(),
    "Repricing.common": CLASSICAL,
    "Repricing.low": set(),
    "Repricing.cap": set(),
    "Repricing.partner": set(),
    "Repricing.validInner": set(),
    "Repricing.inside": set(),
    "Repricing.liftCosts": set(),
    "Repricing.covers": set(),
    "Repricing.localCosts": set(),
    "Repricing.threshold": set(),
    "Repricing.safe": set(),
    "Repricing.margins": set(),
    "Repricing.count": CLASSICAL,
    "Repricing.control": CLASSICAL,
    "Repricing.exchange": CLASSICAL,
    "OneExtra.propagate": BASE,
    "OneExtra.outsidePair": BASE,
    "OneExtra.innerRows": set(),
    "OneExtra.projected": set(),
    "OneExtra.rows": set(),
    "OneExtra.floorAt": set(),
    "OneExtra.enough": set(),
    "OneExtra.margins": set(),
    "OneExtra.count": CLASSICAL,
    "OneExtra.control": CLASSICAL,
    "OneExtra.nonemptyHalf": CLASSICAL,
    "CommonCore.Row": set(),
    "CommonCore.Sub": set(),
    "CommonCore.Full": set(),
    "CommonCore.rest": set(),
    "CommonCore.fire": set(),
    "CommonCore.Map": set(),
    "CommonCore.inc": set(),
    "CommonCore.assign": set(),
    "CommonCore.extensive": set(),
    "CommonCore.increasing": set(),
    "CommonCore.bit": CLASSICAL,
    "CommonCore.count": CLASSICAL,
    "CommonCore.size": CLASSICAL,
    "CommonCore.split": CLASSICAL,
    "CommonCore.whole": CLASSICAL,
    "CommonCore.proper": CLASSICAL,
    "CommonCore.face": set(),
    "CommonCore.decode": set(),
    "CommonCore.encode": set(),
    "CommonCore.short": CLASSICAL,
    "CommonCore.recover": CLASSICAL,
    "CommonCore.uncode": CLASSICAL,
    "CommonCore.restore": CLASSICAL,
    "CommonCore.chosen": set(),
    "CommonCore.traces": BASE,
    "CommonCore.unlisted": CLASSICAL,
    "CommonCore.bridge": CLASSICAL,
    "BoundaryLift.Row": set(),
    "BoundaryLift.Sub": set(),
    "BoundaryLift.count": CLASSICAL,
    "BoundaryLift.mono": CLASSICAL,
    "BoundaryLift.union": CLASSICAL,
    "BoundaryLift.disjoint": CLASSICAL,
    "BoundaryLift.Site": set(),
    "BoundaryLift.Valid": CLASSICAL,
    "BoundaryLift.Data": CLASSICAL,
    "BoundaryLift.near": CLASSICAL,
    "BoundaryLift.insertAt": set(),
    "BoundaryLift.out": CLASSICAL,
    "BoundaryLift.extensive": CLASSICAL,
    "BoundaryLift.fixed": CLASSICAL,
    "BoundaryLift.shrink": CLASSICAL,
    "BoundaryLift.unique": CLASSICAL,
    "BoundaryLift.trigger": CLASSICAL,
    "BoundaryLift.far": CLASSICAL,
    "BoundaryLift.localRule": CLASSICAL,
    "BoundaryLift.increasing": CLASSICAL,
    "BoundaryLift.single": CLASSICAL,
    "BoundaryLift.double": CLASSICAL,
    "BoundaryLift.proper": CLASSICAL,
    "BoundaryLift.forced": CLASSICAL,
    "BoundaryLift.retain": CLASSICAL,
    "BoundaryLift.erase": set(),
    "BoundaryLift.dropOne": CLASSICAL,
    "BoundaryLift.Free": set(),
    "BoundaryLift.transfer": CLASSICAL,
    "EntropyLoss.total": set(),
    "EntropyLoss.bound": set(),
    "EntropyLoss.factor": {"propext"},
    "EntropyLoss.constSum": {"propext"},
    "EntropyLoss.addSum": BASE,
    "EntropyLoss.swap": BASE,
    "EntropyLoss.Row": set(),
    "EntropyLoss.Map": set(),
    "EntropyLoss.bit": CLASSICAL,
    "EntropyLoss.size": CLASSICAL,
    "EntropyLoss.force": set(),
    "EntropyLoss.join": set(),
    "EntropyLoss.fails": set(),
    "EntropyLoss.inc": set(),
    "EntropyLoss.contract": set(),
    "EntropyLoss.lost": set(),
    "EntropyLoss.lossBound": CLASSICAL,
    "EntropyLoss.down": set(),
    "EntropyLoss.event": CLASSICAL,
    "EntropyLoss.single": CLASSICAL,
    "EntropyLoss.pairs": CLASSICAL,
    "EntropyLoss.square": CLASSICAL,
    "EntropyLoss.Balanced": CLASSICAL,
    "EntropyLoss.average": CLASSICAL,
    "EntropyLoss.localCost": CLASSICAL,
    "EntropyLoss.aggregate": CLASSICAL,
    "UpwardSelector.sub": {"propext"},
    "UpwardSelector.base": set(),
    "UpwardSelector.states": set(),
    "UpwardSelector.flags": set(),
    "UpwardSelector.state": {"propext"},
    "UpwardSelector.extend": {"propext"},
    "UpwardSelector.row": {"propext"},
    "UpwardSelector.weight": set(),
    "UpwardSelector.rows": {"propext"},
    "UpwardSelector.lifting": {"propext"},
    "UpwardSelector.colour": {"propext"},
    "UpwardSelector.clashes": set(),
    "UpwardSelector.forced": {"propext"},
    "UpwardSelector.certificate": {"propext"},
    "UpwardSelector.colours": {"propext"},
    "UpwardSelector.limit": {"propext"},
    "UpwardSelector.budget": {"propext"},
    "UpwardSelector.Selector": {"propext"},
    "UpwardSelector.separate": CLASSICAL,
    "UpwardSelector.count": CLASSICAL,
    "UpwardSelector.size": set(),
    "UpwardSelector.slice": CLASSICAL,
    "UpwardSelector.upper": CLASSICAL,
    "UpwardSelector.picks": {"propext"},
    "UpwardSelector.witness": {"propext"},
    "UpwardSelector.localControl": {"propext"},
    "UpwardSelector.nested": CLASSICAL,
    "UpwardSelector.attained": CLASSICAL,
    "UpwardSelector.sharp": {"propext"},
    "UpwardSelector.enlarge": {"propext"},
    "UpwardSelector.routing": {"propext"},
    "UpwardSelector.imageSize": {"propext"},
    "UpwardSelector.images": {"propext"},
    "IntervalCode.pick": CLASSICAL,
    "IntervalCode.mem_pick": CLASSICAL,
    "IntervalCode.cut": CLASSICAL,
    "IntervalCode.tiny": BASE,
    "IntervalCode.hit": set(),
    "IntervalCode.apart": set(),
    "IntervalCode.opposite": BASE,
    "IntervalCode.project": CLASSICAL,
    "IntervalCode.limit": set(),
    "IntervalCode.balanced": CLASSICAL,
    "IntervalCode.count": CLASSICAL,
    "IntervalCode.Label": set(),
    "IntervalCode.keep": set(),
    "IntervalCode.contraction": set(),
    "IntervalCode.monotone": set(),
    "IntervalCode.many": BASE,
    "IntervalCode.survivor": CLASSICAL,
    "IntervalCode.point": set(),
    "IntervalCode.disjoint": set(),
    "IntervalCode.arrow": set(),
    "IntervalCode.split": CLASSICAL,
    "IntervalCode.marked": set(),
    "IntervalCode.avoided": set(),
    "IntervalCode.direction": set(),
    "IntervalCode.packing": CLASSICAL,
    "IntervalCode.bare": BASE,
    "IntervalCode.noSurvivor": CLASSICAL,
    "IntervalCode.letter": CLASSICAL,
    "IntervalCode.traces": CLASSICAL,
    "IntervalCode.example256": CLASSICAL,
})


def audit(report):
    for name, expected in ROOTS.items():
        tag = re.escape("'" + name + "'")
        match = re.search(tag + r" depends on axioms:\s*\[([^]]*)\]", report)
        if match:
            found = {a.strip() for a in match[1].split(",")}
        elif re.search(tag + r" does not depend on any axioms", report):
            found = set()
        else:
            raise ValueError("Missing axiom report for " + name)
        if found != expected:
            raise ValueError(f"{name} expected {expected}, got {found}")


def check_export(stderr):
    # Lean 4.36 can report missing export roots with a zero exit status.
    if stderr:
        message = stderr.decode("utf-8", errors="replace")
        if "PANIC" in message or "not found in environment" in message:
            raise ValueError("Incomplete leanexport output\n" + message)
        print(message, end="", flush=True)


def verify(root):
    env = dict(os.environ, LEAN_PATH=str(root))
    env.setdefault("LEAN_NUM_THREADS", "2")

    def run(*args, **kw):
        return subprocess.run(args, cwd=root, env=env, check=True, **kw)

    def read(*args, **kw):
        return run(*args, text=True, stdout=subprocess.PIPE, **kw).stdout.strip()

    names = [m + ".lean" for m in ORDER + ["Audit"]]
    if sorted(p.name for p in HERE.glob("*.lean")) != sorted(names):
        raise ValueError("Source list differs from the audited build order")
    for name in names + ["lean-toolchain", "nanoda.json"]:
        shutil.copyfile(HERE / name, root / name)

    if (root / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
        raise ValueError("Unexpected toolchain pin")
    version = read("lean", "--version")
    if not re.match(r"Lean \(version 4\.36\.0[,)]", version):
        raise ValueError(version)
    print(version, flush=True)
    # Elan exposes the lean shim but not every tool in the selected release.
    binaries = Path(read("lean", "--print-prefix")) / "bin"
    policy = json.loads((root / "nanoda.json").read_text())
    if (set(policy["permitted_axioms"]) != CLASSICAL or
            policy["unpermitted_axiom_hard_error"] is not True):
        raise ValueError("Unexpected independent kernel policy")

    export_modules = []
    allowed = {"Std"}
    for module in ORDER + ["Audit"]:
        file = module + ".lean"
        source = (root / file).read_text()
        imports = re.findall(r"^\s*import\s+(\S+)", source, re.M)
        if not imports or set(imports) - allowed:
            raise ValueError(f"Unexpected import in {file}")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source):
            raise ValueError(f"Unexpected proof escape in {file}")
        command = ["lean", "-DwarningAsError=true", file]
        if module == "Audit":
            export_modules = imports
            report = read(*command)
            print(report, flush=True)
            audit(report)
        else:
            run(*command, "-o", module + ".olean")
        allowed.add(module)

    proof = root / "proof.ndjson"
    with proof.open("wb") as stream:
        result = run(binaries / "leanexport", *export_modules, "--", *ROOTS,
                     stdout=stream, stderr=subprocess.PIPE)
    check_export(result.stderr)
    with proof.open("rb") as stream:
        print("Export SHA256", hashlib.file_digest(stream, "sha256").hexdigest(), flush=True)
    lean = read(binaries / "leanchecker", "--from-export", proof)
    print(lean, flush=True)
    with proof.open("rb") as stream:
        second = read(binaries / "nanoda_bin", "nanoda.json", stdin=stream)
    print(second, flush=True)
    if ("Lean default kernel accepts the solution" not in lean or
            not re.search(r"Checked [1-9][0-9]* declarations with no errors", second)):
        raise ValueError("Missing replay confirmation")
    print(f"PASS: {len(ROOTS)} exact axiom checks, Lean kernel and Nanoda")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="TLCA-22-standalone-") as tmp:
        verify(Path(tmp))

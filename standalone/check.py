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
Machine Cone Tests Separation Joins Maximum Model Result""".split()
BASE = {"propext", "Quot.sound"}
CLASSICAL = BASE | {"Classical.choice"}
GROUPS = [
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
            report = read(*command)
            print(report, flush=True)
            audit(report)
        else:
            run(*command, "-o", module + ".olean")
        allowed.add(module)

    proof = root / "proof.ndjson"
    with proof.open("wb") as stream:
        run(binaries / "leanexport", "Result", "Example", "EtaSwap", "RigidOrder", "RigidClosed",
            "RigidHom", "FiniteControls", "CubeControls", "Seven", "--", *ROOTS, stdout=stream)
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

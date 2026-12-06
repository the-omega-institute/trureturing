using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.OrbitClosure;

internal sealed class CountableCocycleRefutationDocument : IScribeDocumentDefinition
{
    private static Formula V(string name) => F.Id(name);
    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, V(name), Colon, Sp, type, Comma, Sp, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        Seq(Exists, Sp, V(name), Colon, Sp, type, Comma, Sp, body);
    private static Formula Eqn(Formula a, Formula b) => Seq(a, Sp, Eq, Sp, b);
    private static Formula Not(Formula p) => Seq(Neg, Grp(p));
    private static Formula Imp(Formula p, Formula q) =>
        Seq(Open, p, Close, Sp, Rightarrow, Sp, q);
    private static Formula And(params Formula[] parts)
    {
        Formula result = Seq(Open, parts[0], Close);
        for (var i = 1; i < parts.Length; i++)
            result = new Formula.Logic(result, FormulaLogicOperator.And,
                Seq(Open, parts[i], Close));
        return result;
    }
    private static Formula Or(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula At(Formula f, params Formula[] xs) => C("apply", [f, .. xs]);
    private static Formula Act(Formula a, Formula g, Formula x) => At(a, g, x);
    private static Formula Member(Formula a, Formula b) => Seq(a, Sp, InMacro, Sp, b);
    private static Formula MinusOf(Formula a, Formula b) => Seq(a, Minus, b);
    private static Formula Classes(Formula body, params Formula[] classes)
    {
        Formula[] parts = [];
        for (var i = 0; i < classes.Length; i++)
            parts = [.. parts, Seq(OpenBracket, classes[i], CloseBracket, Sp)];
        return Seq([.. parts, body]);
    }

    public DocumentDefinition Create()
    {
        var type = Seq(Operatorname, Grp(V("Type")));
        var real = Seq(Mathbb, Grp(V("R")));
        var g = V("G"); var x = V("X"); var a = V("alpha"); var c = V("c");
        var h = V("h"); var k = V("g"); var p = V("x"); var u = V("u");
        var maps = C("ContinuousMap", x, real);
        var alphaType = C("MonoidHom", g, C("Homeomorph", x, x));
        var family = C("Function", g, maps);
        var half = Seq(Frac, Grp(D(1)), Grp(D(2)));
        var recovered = C("smul", Seq(Minus, half), At(c, h));
        var cover = All("g", g, All("x", x, Or(
            Eqn(Act(a, k, p), p), Eqn(Act(a, k, p), Act(a, h, p)))));
        var exponent = All("g", g, Eqn(C("mul", k, k), D(1)));
        var reconstruction = All("g", g, All("x", x,
            Eqn(At(c, k, p), At(C("delta", a, recovered), k, p))));
        var transferStatement = All("G", type, All("X", type,
            Classes(All("alpha", alphaType,
                Imp(exponent, All("h", g, Imp(cover, All("c", family,
                    Imp(Member(c, C("Z1", a)), reconstruction)))))),
                C("Group", g), C("TopologicalSpace", x))));

        var ag = V("ActingGroup"); var ps = V("PhaseSpace"); var action = V("action");
        var cmaps = C("ContinuousMap", ps, real);
        var commonTransfer = All("c", C("Function", ag, cmaps),
            Imp(Member(c, C("Z1", action)), Some("u", cmaps, And(
                All("g", ag, All("x", ps, Eqn(At(c, k, p),
                    MinusOf(At(u, Act(action, k, p)), At(u, p))))),
                Seq(C("norm", u), Sp, Eq, Sp, half, Cdot,
                    C("norm", At(c, V("flipElement"))))))));
        var witnessStatement = And(
            C("Countable", ag), C("Infinite", ag), Not(C("GroupFG", ag)),
            C("Nonempty", ps), C("CompactSpace", ps), C("MetrizableSpace", ps),
            C("Injective", action), C("Infinite", C("range", action)),
            All("g", ag, Eqn(C("mul", k, k), D(1))),
            All("g", ag, All("x", ps, Or(Eqn(Act(action, k, p), p),
                Eqn(Act(action, k, p), Act(action, V("flipElement"), p))))),
            All("x", ps, Not(Eqn(Act(action, V("flipElement"), p), p))),
            commonTransfer, Eqn(C("B", action), C("Z1", action)), C("C0Stable", action));

        var criterion = All("G", type, Classes(Imp(Not(C("GroupFG", g)),
            All("X", type, Classes(All("alpha", alphaType,
                Seq(C("C0Stable", a), Sp, Iff, Sp, C("Finite", C("range", a)))),
                C("TopologicalSpace", x), C("CompactSpace", x),
                C("MetrizableSpace", x), C("Nonempty", x)))),
            C("Group", g), C("Countable", g)));
        var provenance = AssessedProvenance.FromRepo(
            LibraryNoteRef.Create("D5/L/Topology/petkovic2026cohomology"));

        return DocumentDefinition.Create(ScribeNode.Create(
            "A countable group with infinite faithful image can have every continuous real cocycle a continuous coboundary.",
            H("Continuous Cohomology with Two-Point Orbits"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("two-point-common-transfer"),
                    DeclarationHandle.Create("D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.two_point_transfer"),
                    H("One continuous transfer from a common flip"),
                    StatementSource.FromAuthor(Disp(transferStatement)), provenance,
                    Blocks(
                        Paragraph(Text("G and X range over independent universes. G is a group and X is any topological space. "
                            + "The homomorphism alpha takes values in actual homeomorphisms of X. Every element has square equal to the identity. "
                            + "The element h is fixed before the cocycle is chosen, and every g sends each x either to x or to alpha(h)(x). "
                            + "Z1(alpha) contains every family c:G to C(X,R) satisfying c(gh)(x)=c(g)(alpha(h)(x))+c(h)(x), for all g,h,x. "
                            + "There is no boundedness condition on the group coordinate.")),
                        Paragraph(Text("For a continuous u, delta(alpha,u)(g)(x)=u(alpha(g)(x))-u(x). "
                            + "The theorem uses the same function u=-(1/2)c(h) for every g and x. It is continuous because c(h) is continuous. "
                            + "The identity equation first gives c(1)(x)=0. If g fixes x, applying the cocycle identity to g squared forces c(g)(x)=0. "
                            + "Otherwise alpha(g)(x)=alpha(h)(x), and hg fixes x. Since hg also has square one, its cocycle value vanishes. "
                            + "Combining this equation with c(h)(alpha(h)(x))=-c(h)(x) gives c(g)(x)=c(h)(x), as required.")),
                        Paragraph(Text("Compactness, metrizability, faithfulness and finite generation are not assumptions of this transfer theorem. "
                            + "The generic theorem also permits empty X, where its pointwise conclusion is vacuous. "
                            + "The transfer is specified by a formula, with no uniqueness assertion for all transfers. Invariant continuous functions may be added."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("faithful-infinite-image-vanishing"),
                    DeclarationHandle.Create("D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.faithful_infinite_image_vanishing"),
                    H("An actual faithful action with closed full coboundary space"),
                    StatementSource.FromAuthor(Disp(witnessStatement)), provenance,
                    Blocks(
                        Paragraph(Text("Let F2 be ZMod 2 with its discrete topology. ActingGroup is the multiplicative form of (N to finitely supported F2) times F2. "
                            + "PhaseSpace is (N to F2) times F2, with its product topology. It is nonempty, compact and metrizable. "
                            + "For g=(v,e), the actual action is alpha(g)(y,b)=(y,b+e+sum_n v(n)y(n)); the sum is over the finite support of v. "
                            + "The displayed action homomorphism lands in Homeomorph(PhaseSpace,PhaseSpace). "
                            + "Each shear is its own inverse, and each coordinate evaluation and finite sum is continuous.")),
                        Paragraph(Text("In the Lean definitions, pairing(v,y) is the finite sum sum_n v(n)y(n). "
                            + "For each fixed y, character(g,y)=e+pairing(v,y) is additive in the group element g=(v,e). "
                            + "The map shear(g) keeps y fixed and adds this character to b. "
                            + "Its continuity and involutivity define shearHomeomorph(g), with shear(g) as both forward and inverse map. "
                            + "The character multiplication identity then gives action:G to Homeomorph(X,X) as an actual homomorphism. "
                            + "Thus the pairing, character and shear describe the same homeomorphism action used by Z1, delta and B.")),
                        Paragraph(Text("The elements supported at one coordinate give an injection of N into ActingGroup. Countability follows from countability of finitely supported functions. "
                            + "This abelian exponent-two group is not finitely generated: Mathlib's CommGroup.finite_of_fg_isMulTorsion would otherwise make it finite. "
                            + "Evaluating a shear at y=0 recovers e. Evaluating it at each coordinate unit vector then recovers every v(n). "
                            + "Thus the action is faithful and its image is infinite.")),
                        Paragraph(Text("The element flipElement=(0,1) sends (y,b) to (y,b+1). "
                            + "Every actual orbit consists of those two points, because a value in F2 is either 0 or 1. "
                            + "The common-transfer theorem therefore applies to every continuous real cocycle on this same action. "
                            + "It supplies u=-(1/2)c(flipElement), with exact supremum norm norm(u)=(1/2)norm(c(flipElement)). "
                            + "Mathlib's norm_smul gives this equality because the absolute value of -1/2 is 1/2; it also implies the corresponding upper bound for this same transfer. "
                            + "There is no assertion that the image is finite: there are infinitely many independent shears acting on the two-point fibers.")),
                        Paragraph(Text("B(alpha) is the image of the actual operator delta from C(PhaseSpace,R) into ActingGroup to C(PhaseSpace,R). "
                            + "Z1(alpha) is the subset cut out by the right-ordered cocycle equation. Both use that same ambient product of the usual supremum-norm Banach spaces. "
                            + "The theorem proves equality B(alpha)=Z1(alpha) as subsets of this ambient space. "
                            + "C0Stable(alpha) is closedness of B(alpha) inside Z1(alpha) with its induced product topology. "
                            + "The equality makes this subset the whole cocycle space, so it is closed. Uniform convergence in x is retained separately at every group coordinate."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("countable-finite-image-criterion-refutation"),
                    DeclarationHandle.Create("D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.result"),
                    H("Negation of the non-finitely-generated finite-image criterion"),
                    StatementSource.FromAuthor(Disp(Not(criterion))), provenance,
                    Blocks(
                        Paragraph(Text("The definition claim has type Prop and is exactly the displayed universal criterion before negation: "
                            + "for every countable non-finitely-generated group and every nonempty compact metrizable space, "
                            + "closedness of continuous coboundaries in continuous cocycles is equivalent to finite image of the actual homeomorphism action. "
                            + "Here the quantified G and X have Lean type Type 0. The generic two_point_transfer theorem instead has independent universe parameters. "
                            + "The theorem result has type Not claim. The preceding faithful action has closed coboundary space and infinite image, contradicting the necessary direction.")),
                        Paragraph(Text("The source Introduction fixes a compact metric space and the uniform norm on real continuous functions. "
                            + "Definition 2.1 specifies the right-ordered cocycle identity and this same coboundary operator; Definition 2.3 defines stability as closedness in the cocycle space. "
                            + "Section 7, item (1), of Petkovic's arXiv:2607.11171v1 asks about countable non-finitely-generated groups and explicitly uses uniform convergence on each group element. "
                            + "This is the product over g of the uniform-norm function spaces, rather than pointwise convergence in x. "
                            + "The compiled claim explicitly requires nonempty X. For empty X, Homeomorph(X,X) has one element and both cocycle and coboundary spaces have one element, "
                            + "so that convention supplies no counterexample. The nonempty witness refutes the source criterion and also its unrestricted all-countable-group extension.")),
                        Paragraph(Text("The question is Section 7, item (1), of Petkovic's arXiv:2607.11171v1. "
                            + "Its finitely-generated Theorem A and smooth circle conjecture have separate hypotheses and are unaffected. "
                            + "This construction says nothing specific about the group Q. The mathematical construction and derivation here are attributed to this repository; "
                            + "the source supplies the question and definitions. A finite literature search does not establish originality or publication priority."))),
                    DescribeRole.Theorem,
                    new OpenProblemResolutionClaim(
                        ProblemSlugRef.Create("petkovic-2026-countable-non-finitely-generated-c0-stability"),
                        ResolutionKind.Refuted)))));
    }
}

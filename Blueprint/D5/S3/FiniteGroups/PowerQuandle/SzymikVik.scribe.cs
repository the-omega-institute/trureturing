using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.PowerQuandle;

internal sealed class SzymikVikDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/szymikvik2025powerquandles");

    private static readonly LibraryNoteRef Quotient =
        LibraryNoteRef.Create("D5/L/FiniteGroups/jezernikmoravec2015commutators");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two nonisomorphic groups of order 6561 have isomorphic underlying power quandles.",
        H("Finite groups with isomorphic power quandles"),
        Blocks(Describe.Lean(
            DescribeId.Create("szymik-vik-question-3-4"),
            DeclarationHandle.Create("D5/S3/FiniteGroups/PowerQuandle/SzymikVik.question_3_4"),
            H("Szymik–Vik Question 3.4"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source, Quotient),
            Blocks(
                Paragraph(Text(
                    "Question 3.4 asks for two nonisomorphic finite groups with isomorphic "
                    + "underlying power quandles. Definition 1.1 and Example 1.2 specify one "
                    + "bijection that preserves the identity, left conjugation and every integer power. "
                    + "Both groups in this construction have order 6561.")),
                Paragraph(Text(
                    "The first group adds an alternating bilinear form to the four central coordinates. "
                    + "The second adds its projection to three central coordinates and adjoins an "
                    + "independent fourth coordinate. The quotient in this construction is the p = 3 "
                    + "case of Jezernik–Moravec's group in Theorem 2.13, arXiv:1307.6533v2. "
                    + "Their commutativity-preserving extensions provide the framework for the projection.")),
                Paragraph(Text(
                    "For base vectors (a,b,c,d) and (A,B,C,D), the form has coordinates "
                    + "(aB−bA, bC−cB, bD−dB, cD−dC). The projection sends z to "
                    + "(z₁₂−z₃₄, z₂₃, z₂₄). Its kernel is spanned by (1,0,0,1). "
                    + "The unit is the zero tuple and inversion negates the coordinates.")),
                Paragraph(Text(
                    "For each base vector, a linear functional on the central coordinates sends the "
                    + "kernel generator to one, annihilates the bilinear form with that base vector, "
                    + "and stays unchanged when the base vector is scaled by a nonzero residue. "
                    + "The bijection keeps the base vector and the three projected coordinates. "
                    + "It uses this functional for the fourth coordinate. The inverse lifts the "
                    + "projected coordinates and adjusts by a multiple of the kernel generator. "
                    + "Conjugation adds twice the bilinear form, so the functional preserves the last "
                    + "coordinate of the conjugated element. All integer powers act by scalar "
                    + "multiplication, including the zero residue and negative exponents.")),
                Paragraph(Text(
                    "Every central element of the first group is a product of four commutators. "
                    + "In the second group, the last-coordinate homomorphism kills all commutators "
                    + "and is nontrivial on the center. Pulling a central element with last coordinate "
                    + "one back through a multiplicative isomorphism contradicts these properties."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("szymik-vik-2025-power-quandle-question-3-4"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var g = F.Id("G");
        var h = F.Id("H");
        var f = F.Id("f");
        var x = F.Id("x");
        var y = F.Id("y");
        var n = F.Id("n");
        var one = D(1);
        var order = D(6, 5, 6, 1);
        var fx = App(f, x);
        var fy = App(f, y);
        var product = Seq(x, Sp, y, Sp, Inverse(x));
        var conjugation = Seq(Forall, Sp, Binder(Seq(x, Comma, y), g), Comma, Sp,
            App(f, product), Sp, Eq, Sp, fx, Sp, fy, Sp, Inverse(fx));
        var powers = Seq(Forall, Sp, Binder(x, g), Sp,
            Binder(n, Seq(Mathbb, Grp(F.Id("Z")))), Comma, Sp,
            App(f, new Formula.Power(x, n)), Sp, Eq, Sp, new Formula.Power(fx, n));
        var groupIso = Seq(g, Sp, new Formula.Power(Equiv, Star), Sp, h);
        return Seq(Exists, Sp, Binder(Seq(g, Comma, h), F.Id("Type")), Sp,
            Binder(F.Id("g"), App(F.Id("Group"), g)), Sp, Binder(F.Id("h"), App(F.Id("Group"), h)), Sp,
            Binder(F.Id("u"), App(F.Id("Finite"), g)), Sp, Binder(F.Id("v"), App(F.Id("Finite"), h)), Comma, Sp,
            App(F.Id("card"), g), Sp, Eq, Sp, order, Sp, Land, Sp,
            App(F.Id("card"), h), Sp, Eq, Sp, order, Sp, Land, Sp,
            Neg, Sp, App(F.Id("Nonempty"), groupIso), Sp, Land, Sp,
            Par(Seq(Exists, Sp, Binder(f, Seq(g, Sp, Equiv, Sp, h)), Comma, Sp,
                App(f, one), Sp, Eq, Sp, one, Sp, Land, Sp,
                Par(conjugation), Sp, Land, Sp, Par(powers))));
    }

    private static Formula App(Formula fn, Formula arg) => Seq(fn, Par(arg));
    private static Formula Par(Formula arg) => Seq(Open, arg, Close);
    private static Formula Binder(Formula variables, Formula type) =>
        Par(Seq(variables, Sp, Colon, Sp, type));
    private static Formula Inverse(Formula arg) => new Formula.Power(arg, Seq(Minus, D(1)));
}

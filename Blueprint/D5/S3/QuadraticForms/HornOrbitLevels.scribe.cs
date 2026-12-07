using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class HornOrbitLevelsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/HornOrbitLevels";
    private const string Digest =
        "Rational scalings on the unshifted Horn orbit attain every positive Parrilo SOS level.";
    private static readonly LibraryNoteRef Gnp =
        LibraryNoteRef.Create("D5/L/Quantum/gnp2025dickeextensions");

    private static readonly LibraryNoteRef ShenZhong =
        LibraryNoteRef.Create("D5/L/QuadraticForms/shenzhong2026parriloseparators");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Every positive Parrilo level on the Horn orbit"),
        Blocks(
            Paragraph(Text("The cone "), Ref("D5/S3/QuadraticForms/ParriloHierarchy.K"),
                Text(" at level k and dimension n consists of all real symmetric n-by-n matrices "
                    + "M for which the polynomial below is a finite sum of squares of real "
                    + "polynomials in the indeterminates x. The sums run over all indices and "
                    + "all ordered pairs, respectively.")),
            new DocumentBlock.DisplayFormula(ParriloPolynomial()),
            Describe.Lean(
                DescribeId.Create("horn-orbit-every-positive-level"),
                DeclarationHandle.Create(Module + ".result"),
                H("A rational Horn scaling of each minimal level"),
                StatementSource.FromAuthor(Disp(OrbitStatement())),
                AssessedProvenance.FromRepo(ShenZhong),
                Blocks(
                    Paragraph(Text("On Fin(5), H has diagonal entries one, entries minus one "
                        + "on the undirected cycle edges, and entries one on the other pairs. "
                        + "For t at least one, D(t) is diagonal with first entry 1/t and four "
                        + "remaining entries one. The matrix M(t) is D(t) H D(t), and t is "
                        + "coerced to the reals in M(t). This is the orbit existence question "
                        + "from Shen and Zhong, arXiv:2608.27743v1, Section 15, first question, "
                        + "with the stronger restriction to a single ray and rational parameters.")),
                    Paragraph(Text("Rescaling one variable puts t on the first squared variable "
                        + "of the multiplier. The weighted Horn identity behind Laurent and "
                        + "Vargas's level-one characterization and Schweighofer and Vargas's "
                        + "Lemma 33 gives certificates for the sum of squares of the variables "
                        + "and for that sum plus the first squared variable, each multiplied "
                        + "by the Horn quartic. A difference-of-powers identity then allows a "
                        + "positive increase in t after adding one level.")),
                    Paragraph(Text("At a fixed level the feasible parameters form a closed initial "
                        + "interval. Unboundedness would concentrate the normalized multiplier "
                        + "on the first variable. Fixed-degree SOS closedness and Reznick's "
                        + "square-factor cancellation would then make the Horn quartic a sum "
                        + "of squares, contradicting the constraints from its zeros on the "
                        + "odd cycle. This is the scaling obstruction underlying Dickinson, "
                        + "Dür, Gijben and Hildebrand's diagonal-orbit result. The interval "
                        + "endpoints strictly increase, so rational density gives a witness "
                        + "between successive endpoints. The unscaled Horn matrix gives the "
                        + "level-one witness."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("shen-zhong-2026-horn-orbit-entry-levels"),
                    ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("parrilo-adjacent-strictness"),
                DeclarationHandle.Create(Module + ".adjacent_strict"),
                H("Strict adjacent inclusions in every dimension at least five"),
                StatementSource.FromAuthor(Disp(StrictnessStatement())),
                AssessedProvenance.FromRepo(Gnp),
                Blocks(Paragraph(Text("This gives Question 8.21 of Gulati, Nechita and Park, "
                    + "arXiv:2509.15201v4, for every level at least one, and includes the "
                    + "classical level-zero step. Multiplication by the sum of squares "
                    + "of the variables gives nesting. Duplicating coordinates replaces "
                    + "each squared variable by the sum of the squared variables in its "
                    + "fiber. The even-form SOS representation gives membership after "
                    + "duplication. Keeping one variable in each fiber recovers the "
                    + "original polynomial and transfers exclusion at the lower level."))),
                DescribeRole.Theorem))));

    private static Formula OrbitStatement()
    {
        var r = F.Id("r");
        var t = F.Id("t");
        var m = Seq(F.Id("M"), Open, t, Close);
        var previous = Seq(m, Sp, InMacro, Sp, Level(D(5), Seq(r, Minus, D(1))));
        return Seq(Forall, Sp, r, Sp, InMacro, Sp, NumberSet("N"), Comma, Sp,
            D(1), Sp, Leq, Sp, r, Sp, Implies, Sp,
            Exists, Sp, t, Sp, InMacro, Sp, NumberSet("Q"), Comma, Sp,
            D(1), Sp, Leq, Sp, t, Sp, Land, Sp,
            m, Sp, InMacro, Sp, Level(D(5), r), Sp, Land, Sp,
            new Formula.Not(Seq(Open, previous, Close)));
    }

    private static Formula StrictnessStatement()
    {
        var n = F.Id("n");
        var r = F.Id("r");
        var lower = Level(n, r);
        var upper = Level(n, Seq(r, Plus, D(1)));
        return Seq(Forall, Sp, n, Comma, Sp, r, Sp, InMacro, Sp, NumberSet("N"), Comma, Sp,
            D(5), Sp, Leq, Sp, n, Sp, Implies, Sp,
            Open, lower, Sp, Subseteq, Sp, upper, Sp, Land, Sp, lower, Sp, Neq, Sp, upper, Close);
    }

    private static Formula NumberSet(string name) => Seq(Mathbb, Grp(F.Id(name)));

    private static Formula Level(Formula n, Formula r) =>
        new Formula.Power(new Formula.Subscript(F.Id("K"), n), r);

    private static Formula ParriloPolynomial()
    {
        var i = F.Id("i");
        var j = F.Id("j");
        var x = F.Id("x");
        var xiSquared = new Formula.Power(new Formula.Subscript(x, i), D(2));
        var xjSquared = new Formula.Power(new Formula.Subscript(x, j), D(2));
        var sum = new Formula.Power(Seq(Open, new Formula.Subscript(Sum, i), Sp, xiSquared, Close), F.Id("k"));
        return Seq(sum, Sp, Open, new Formula.Subscript(Sum, Seq(i, Comma, j)), Sp,
            new Formula.Subscript(F.Id("M"), Seq(i, j)), Sp, xiSquared, Sp, xjSquared, Close);
    }
}

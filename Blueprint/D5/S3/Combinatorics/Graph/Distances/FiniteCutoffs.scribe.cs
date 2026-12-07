using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class FiniteCutoffsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hinge cutoffs along an arm.",
        H("Hinge cutoffs along an arm"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("upperterm"),
                DeclarationHandle.Create(Module + ".upperTerm"),
                H("Upper hinge before truncation"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, Beta, Sp, F.Id("a"), Sp, F.Id("H"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("j"), Sp, Colon, Sp,
                    Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, Named("upperTerm"), Sp, Open, Sp,
                    F.Id("n"), Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("H"), Sp, Comma, Sp,
                    F.Id("j"), Sp, Close, Sp, Eq, Sp, F.Id("H"), Sp, Plus, Sp, F.Id("g"), Sp, Open, Sp, F.Id("n"), Sp,
                    Comma, Sp, F.Id("a"), Sp, Close, Sp, Minus, Sp, F.Id("g"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp,
                    F.Id("j"), Sp, Close, Sp, Minus, Sp, Beta))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Subtract the upper threshold from the height indexed from the tip."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lowerterm"),
                DeclarationHandle.Create(Module + ".lowerTerm"),
                H("Lower hinge before truncation"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, Alpha, Sp, F.Id("a"), Sp, F.Id("H"), Sp, Colon, Sp,
                    Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("j"), Sp,
                    Colon, Sp, Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, Named("lowerTerm"), Sp, Open, Sp,
                    F.Id("n"), Sp, Comma, Sp, Alpha, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("H"), Sp, Comma, Sp,
                    F.Id("j"), Sp, Close, Sp, Eq, Sp, Alpha, Sp, Minus, Sp, Open, Sp, F.Id("H"), Sp, Plus, Sp,
                    Open, Sp, F.Id("j"), Sp, Plus, Sp, D(1), Sp, Close, Sp, Cdot, Sp, Open, Sp, F.Id("n"), Sp,
                    Minus, Sp, D(2), Sp, Cdot, Sp, F.Id("a"), Sp, Plus, Sp, F.Id("j"), Sp, Close, Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Subtract the height indexed from the root end from the lower threshold."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("excess"),
                DeclarationHandle.Create(Module + ".excess"),
                H("Negative arm charge"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, Alpha, Sp, Beta, Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("a"), Sp, Colon, Sp,
                    Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("H"), Sp,
                    Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Named("excess"), Sp, Open, Sp,
                    F.Id("n"), Sp, Comma, Sp, Alpha, Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp,
                    F.Id("H"), Sp, Close, Sp, Eq, Sp,
                    new Formula.Subscript(Sum, Grp(F.Id("j"), Sp, Lt, Sp, F.Id("a"))), Sp, Named("max"), Sp, Open, Sp,
                    D(0), Sp, Comma, Sp, Named("upperTerm"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, Beta, Sp,
                    Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("H"), Sp, Comma, Sp, F.Id("j"), Sp, Close, Sp, Close, Sp,
                    Plus, Sp, new Formula.Subscript(Sum, Grp(F.Id("j"), Sp, Lt, Sp, F.Id("a"))), Sp, Named("max"), Sp,
                    Open, Sp, D(0), Sp, Comma, Sp, Named("lowerTerm"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp,
                    Alpha, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("H"), Sp, Comma, Sp, F.Id("j"), Sp, Close, Sp,
                    Close, Sp, Minus, Sp, F.Id("a"), Sp, Cdot, Sp, Alpha))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Sum the positive parts of the two hinge terms and subtract the arm length times the "
                        + "lower threshold."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("q-monotone"),
                DeclarationHandle.Create(Module + ".q_monotone"),
                H("Monotonicity of centered path ranks"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp,
                    Comma, Sp, Forall, Sp, Open, Sp, F.Id("i"), Sp, F.Id("j"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, D(0), Sp, Leq, Sp, Varepsilon, Sp, Land, Sp,
                    F.Id("i"), Sp, Leq, Sp, F.Id("j"), Sp, Implies, Sp, F.Id("q"), Sp, Open, Sp, Varepsilon, Sp,
                    Comma, Sp, F.Id("i"), Sp, Close, Sp, Leq, Sp, F.Id("q"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp,
                    F.Id("j"), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The quadratic is nondecreasing on the natural number ranks for every nonnegative "
                        + "parity parameter."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("g-monotone"),
                DeclarationHandle.Create(Module + ".g_monotone"),
                H("Monotonicity of integrated cuts"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp,
                    Comma, Sp, Forall, Sp, Open, Sp, F.Id("m"), Sp, F.Id("i"), Sp, F.Id("j"), Sp, Colon, Sp,
                    Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, D(2), Sp, Cdot, Sp, F.Id("m"), Sp, Leq, Sp,
                    F.Id("n"), Sp, Land, Sp, F.Id("i"), Sp, Leq, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("m"), Sp,
                    Implies, Sp, F.Id("g"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, F.Id("i"), Sp, Close, Sp, Leq, Sp,
                    F.Id("g"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, F.Id("j"), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The integrated cut polynomial is nondecreasing on cut sizes up to half the order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reverse-height"),
                DeclarationHandle.Create(Module + ".reverse_height"),
                H("Changing the direction of arm indexing"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, Beta, Sp, F.Id("H"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("a"), Sp, F.Id("j"), Sp,
                    F.Id("z"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, F.Id("j"), Sp,
                    Plus, Sp, F.Id("z"), Sp, Plus, Sp, D(1), Sp, Eq, Sp, F.Id("a"), Sp, Implies, Sp,
                    Named("upperTerm"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp,
                    Comma, Sp, F.Id("H"), Sp, Comma, Sp, F.Id("j"), Sp, Close, Sp, Eq, Sp, F.Id("H"), Sp, Plus, Sp,
                    Open, Sp, F.Id("z"), Sp, Plus, Sp, D(1), Sp, Close, Sp, Cdot, Sp, Open, Sp, F.Id("n"), Sp,
                    Minus, Sp, D(2), Sp, Cdot, Sp, F.Id("a"), Sp, Plus, Sp, F.Id("z"), Sp, Close, Sp, Minus, Sp,
                    Beta))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Complementary indices identify the same vertex height in the two arm orders."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("root-excess"),
                DeclarationHandle.Create(Module + ".root_excess"),
                H("An arm attached at height zero"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, Kappa, Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp,
                    Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("r"), Sp, F.Id("M"), Sp, F.Id("a"), Sp,
                    F.Id("d"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, D(0), Sp, Leq, Sp,
                    Varepsilon, Sp, Leq, Sp, D(1), Sp, Land, Sp, D(0), Sp, Leq, Sp, Kappa, Sp, Leq, Sp, D(1), Sp,
                    Land, Sp, F.Id("a"), Sp, Plus, Sp, F.Id("d"), Sp, Eq, Sp, F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp,
                    Land, Sp, Open, Sp, F.Id("r"), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, Kappa, Sp,
                    Close, Sp, Close, Sp, Leq, Sp, Open, Sp, F.Id("M"), Sp, Cdot, Sp, Open, Sp, F.Id("M"), Sp,
                    Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Implies, Sp,
                    Named("excess"), Sp, Open, Sp, Open, Sp, D(2), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp,
                    F.Id("M"), Sp, Close, Sp, Plus, Sp, Varepsilon, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("r"), Sp,
                    Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp, Open, Sp,
                    F.Id("M"), Sp, Cdot, Sp, Open, Sp, F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp,
                    Close, Sp, Close, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp, D(0), Sp, Close, Sp, Leq, Sp, D(0)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Taking cutoffs at the positive parts reduces the excess to the support inequality at "
                        + "height zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("adjacent-excess"),
                DeclarationHandle.Create(Module + ".adjacent_excess"),
                H("Adjacent arm excesses"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, Kappa, Sp, F.Id("H"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("r"), Sp, F.Id("M"), Sp,
                    F.Id("a"), Sp, F.Id("d"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp,
                    D(0), Sp, Leq, Sp, Varepsilon, Sp, Leq, Sp, D(1), Sp, Land, Sp, D(0), Sp, Leq, Sp, Kappa, Sp,
                    Leq, Sp, D(1), Sp, Land, Sp, D(1), Sp, Leq, Sp, F.Id("a"), Sp, Land, Sp, D(1), Sp, Leq, Sp,
                    F.Id("d"), Sp, Land, Sp, F.Id("a"), Sp, Plus, Sp, F.Id("d"), Sp, Eq, Sp, F.Id("r"), Sp, Plus, Sp,
                    F.Id("M"), Sp, Land, Sp, Open, Sp, F.Id("r"), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp,
                    Kappa, Sp, Close, Sp, Close, Sp, Leq, Sp, Open, Sp, F.Id("M"), Sp, Cdot, Sp, Open, Sp,
                    F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Land, Sp,
                    D(0), Sp, Leq, Sp, F.Id("H"), Sp, Leq, Sp, F.Id("q"), Sp, Open, Sp, Varepsilon, Sp, Comma, Sp,
                    F.Id("d"), Sp, Minus, Sp, D(1), Sp, Close, Sp, Implies, Sp, Open, Sp, F.Id("a"), Sp, Plus, Sp,
                    D(1), Sp, Close, Sp, Cdot, Sp, Named("max"), Sp, Open, Sp, D(0), Sp, Comma, Sp,
                    Named("excess"), Sp, Open, Sp, Open, Sp, D(2), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp,
                    F.Id("M"), Sp, Close, Sp, Plus, Sp, Varepsilon, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("r"), Sp,
                    Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp, Open, Sp,
                    F.Id("M"), Sp, Cdot, Sp, Open, Sp, F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp,
                    Close, Sp, Close, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("H"), Sp, Close, Sp, Close, Sp,
                    Leq, Sp, F.Id("a"), Sp, Cdot, Sp, Named("max"), Sp, Open, Sp, D(0), Sp, Comma, Sp,
                    Named("excess"), Sp, Open, Sp, Open, Sp, D(2), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp,
                    F.Id("M"), Sp, Close, Sp, Plus, Sp, Varepsilon, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("r"), Sp,
                    Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp, Open, Sp,
                    F.Id("M"), Sp, Cdot, Sp, Open, Sp, F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp,
                    Close, Sp, Close, Sp, Comma, Sp, F.Id("a"), Sp, Plus, Sp, D(1), Sp, Comma, Sp, F.Id("H"), Sp,
                    Close, Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "For a positive arm length and a feasible common attachment height, the positive excess "
                        + "per vertex is nondecreasing when the arm grows by one."))),
                DescribeRole.Theorem))));
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
}

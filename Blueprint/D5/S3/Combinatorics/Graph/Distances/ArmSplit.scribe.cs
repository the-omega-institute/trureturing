using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class ArmSplitDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/ArmSplit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Splitting the clipped charge of a path arm.",
        H("Splitting the clipped charge of a path arm"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("armsum"),
                DeclarationHandle.Create(Module + ".armSum"),
                H("Charge along a path arm"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("n"), Sp, Alpha, Sp, Beta, Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("a"), Sp, Colon, Sp,
                    Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("H"), Sp,
                    Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Named("armSum"), Sp, Open, Sp,
                    F.Id("n"), Sp, Comma, Sp, Alpha, Sp, Comma, Sp, Beta, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp,
                    F.Id("H"), Sp, Close, Sp, Eq, Sp,
                    new Formula.Subscript(Sum, Grp(F.Id("j"), Sp, Lt, Sp, F.Id("a"))), Sp, Open, Sp, Named("min"), Sp,
                    Open, Sp, F.Id("H"), Sp, Plus, Sp, F.Id("g"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp,
                    F.Id("a"), Sp, Close, Sp, Minus, Sp, F.Id("g"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp,
                    F.Id("j"), Sp, Close, Sp, Comma, Sp, Alpha, Sp, Close, Sp, Minus, Sp, Named("max"), Sp, Open, Sp,
                    D(0), Sp, Comma, Sp, Named("upperTerm"), Sp, Open, Sp, F.Id("n"), Sp, Comma, Sp, Beta, Sp,
                    Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("H"), Sp, Comma, Sp, F.Id("j"), Sp, Close, Sp, Close, Sp,
                    Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Sum the lower-capped heights after subtracting their positive excess above the upper "
                        + "threshold."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tip-feasibility"),
                DeclarationHandle.Create(Module + ".tip_feasibility"),
                H("Height at the tip of an arm"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp,
                    Comma, Sp, Forall, Sp, Open, Sp, F.Id("m"), Sp, F.Id("s"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, F.Id("s"), Sp, Leq, Sp, F.Id("m"), Sp, Implies, Sp,
                    F.Id("g"), Sp, Open, Sp, D(2), Sp, Cdot, Sp, F.Id("m"), Sp, Plus, Sp, Varepsilon, Sp, Comma, Sp,
                    F.Id("m"), Sp, Close, Sp, Minus, Sp, F.Id("g"), Sp, Open, Sp, D(2), Sp, Cdot, Sp, F.Id("m"), Sp,
                    Plus, Sp, Varepsilon, Sp, Comma, Sp, F.Id("s"), Sp, Close, Sp, Eq, Sp, F.Id("q"), Sp, Open, Sp,
                    Varepsilon, Sp, Comma, Sp, F.Id("m"), Sp, Minus, Sp, F.Id("s"), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The difference of integrated increments at the full half length and the given cut size "
                        + "is the centered quadratic at the complementary index."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("arm-nonneg"),
                DeclarationHandle.Create(Module + ".arm_nonneg"),
                H("Nonnegative charge at zero attachment height"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, Kappa, Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp,
                    Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("r"), Sp, F.Id("M"), Sp, F.Id("a"), Sp, Colon, Sp,
                    Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, D(0), Sp, Leq, Sp, Varepsilon, Sp, Leq, Sp,
                    D(1), Sp, Land, Sp, D(0), Sp, Leq, Sp, Kappa, Sp, Leq, Sp, D(1), Sp, Land, Sp, F.Id("a"), Sp,
                    Leq, Sp, F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp, Land, Sp, Open, Sp, F.Id("r"), Sp, Cdot, Sp,
                    Open, Sp, F.Id("r"), Sp, Plus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Leq, Sp, Open, Sp,
                    F.Id("M"), Sp, Cdot, Sp, Open, Sp, F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp,
                    Close, Sp, Close, Sp, Implies, Sp, D(0), Sp, Leq, Sp, Named("armSum"), Sp, Open, Sp, Open, Sp,
                    D(2), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp, Close, Sp, Plus, Sp,
                    Varepsilon, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("r"), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp,
                    Plus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("M"), Sp, Cdot, Sp, Open, Sp,
                    F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp,
                    F.Id("a"), Sp, Comma, Sp, D(0), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "A feasible arm attached at height zero has nonnegative total charge."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("arm-split"),
                DeclarationHandle.Create(Module + ".arm_split"),
                H("Clipped arm charge under splitting"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Varepsilon, Sp, Kappa, Sp, F.Id("H"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("r"), Sp, F.Id("M"), Sp,
                    F.Id("a"), Sp, F.Id("b"), Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp,
                    D(0), Sp, Leq, Sp, Varepsilon, Sp, Leq, Sp, D(1), Sp, Land, Sp, D(0), Sp, Leq, Sp, Kappa, Sp,
                    Leq, Sp, D(1), Sp, Land, Sp, D(1), Sp, Leq, Sp, F.Id("a"), Sp, Land, Sp, D(1), Sp, Leq, Sp,
                    F.Id("b"), Sp, Land, Sp, F.Id("a"), Sp, Plus, Sp, F.Id("b"), Sp, Leq, Sp, F.Id("r"), Sp, Plus, Sp,
                    F.Id("M"), Sp, Land, Sp, Open, Sp, F.Id("r"), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp,
                    Kappa, Sp, Close, Sp, Close, Sp, Leq, Sp, Open, Sp, F.Id("M"), Sp, Cdot, Sp, Open, Sp,
                    F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Land, Sp,
                    D(0), Sp, Leq, Sp, F.Id("H"), Sp, Leq, Sp, F.Id("g"), Sp, Open, Sp, Open, Sp, D(2), Sp, Cdot, Sp,
                    Open, Sp, F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp, Close, Sp, Plus, Sp, Varepsilon, Sp, Close, Sp,
                    Comma, Sp, F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp, Close, Sp, Minus, Sp, F.Id("g"), Sp, Open, Sp,
                    Open, Sp, D(2), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp, Close, Sp,
                    Plus, Sp, Varepsilon, Sp, Close, Sp, Comma, Sp, F.Id("a"), Sp, Plus, Sp, F.Id("b"), Sp, Close, Sp,
                    Implies, Sp, Named("min"), Sp, Open, Sp, D(0), Sp, Comma, Sp, Named("armSum"), Sp, Open, Sp,
                    Open, Sp, D(2), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp, Close, Sp,
                    Plus, Sp, Varepsilon, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("r"), Sp, Cdot, Sp, Open, Sp,
                    F.Id("r"), Sp, Plus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("M"), Sp,
                    Cdot, Sp, Open, Sp, F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp,
                    Close, Sp, Comma, Sp, F.Id("a"), Sp, Plus, Sp, F.Id("b"), Sp, Comma, Sp, F.Id("H"), Sp, Close, Sp,
                    Close, Sp, Leq, Sp, Named("min"), Sp, Open, Sp, D(0), Sp, Comma, Sp, Named("armSum"), Sp, Open, Sp,
                    Open, Sp, D(2), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp, Close, Sp,
                    Plus, Sp, Varepsilon, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("r"), Sp, Cdot, Sp, Open, Sp,
                    F.Id("r"), Sp, Plus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("M"), Sp,
                    Cdot, Sp, Open, Sp, F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp,
                    Close, Sp, Comma, Sp, F.Id("a"), Sp, Comma, Sp, F.Id("H"), Sp, Close, Sp, Close, Sp, Plus, Sp,
                    Named("min"), Sp, Open, Sp, D(0), Sp, Comma, Sp, Named("armSum"), Sp, Open, Sp, Open, Sp, D(2), Sp,
                    Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, F.Id("M"), Sp, Close, Sp, Plus, Sp, Varepsilon, Sp,
                    Close, Sp, Comma, Sp, Open, Sp, F.Id("r"), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp,
                    Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("M"), Sp, Cdot, Sp, Open, Sp,
                    F.Id("M"), Sp, Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp,
                    F.Id("b"), Sp, Comma, Sp, F.Id("H"), Sp, Close, Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "At a common feasible attachment height, the charge clipped above at zero for the "
                        + "combined arm is at most the sum of the two clipped charges."))),
                DescribeRole.Theorem))));
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
}

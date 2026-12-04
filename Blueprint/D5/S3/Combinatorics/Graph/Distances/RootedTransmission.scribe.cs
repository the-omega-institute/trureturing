using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class RootedTransmissionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/RootedTransmission";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nonnegative transmission charge at a centroid.",
        H("Nonnegative transmission charge at a centroid"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("capcharge"),
                DeclarationHandle.Create(Module + ".capCharge"),
                H("Charge of one centered transmission"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, Alpha, Sp, Beta, Sp, F.Id("x"), Sp, Colon, Sp, Mathbb, Sp,
                    Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Named("capCharge"), Sp, Open, Sp, Alpha, Sp, Comma, Sp,
                    Beta, Sp, Comma, Sp, F.Id("x"), Sp, Close, Sp, Eq, Sp, Named("min"), Sp, Open, Sp, F.Id("x"), Sp,
                    Comma, Sp, Alpha, Sp, Close, Sp, Minus, Sp, Named("max"), Sp, Open, Sp, D(0), Sp, Comma, Sp,
                    F.Id("x"), Sp, Minus, Sp, Beta, Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Cap the height at the lower threshold and subtract the positive excess above the upper "
                        + "threshold."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("centeredheight"),
                DeclarationHandle.Create(Module + ".centeredHeight"),
                H("Centering at a reference vertex"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("V"), Sp, Colon, Sp, Named("Type"), Sp, Close, Sp, Comma, Sp,
                    OpenBracket, Sp, Named("Fintype"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, CloseBracket, Sp,
                    Forall, Sp, Open, Sp, F.Id("G"), Sp, Colon, Sp, Named("SimpleGraph"), Sp, Open, Sp, F.Id("V"), Sp,
                    Close, Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("c"), Sp, F.Id("v"), Sp, Colon, Sp,
                    F.Id("V"), Sp, Close, Sp, Comma, Sp, Named("centeredHeight"), Sp, Open, Sp, F.Id("G"), Sp,
                    Comma, Sp, F.Id("c"), Sp, Comma, Sp, F.Id("v"), Sp, Close, Sp, Eq, Sp, Named("transmission"), Sp,
                    Open, Sp, F.Id("G"), Sp, Comma, Sp, F.Id("v"), Sp, Close, Sp, Minus, Sp, Named("transmission"), Sp,
                    Open, Sp, F.Id("G"), Sp, Comma, Sp, F.Id("c"), Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Subtract the reference transmission from each vertex transmission."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("treecharge-nonneg"),
                DeclarationHandle.Create(Module + ".treeCharge_nonneg"),
                H("Nonnegative total charge"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Open, Sp, F.Id("V"), Sp, Colon, Sp, Named("Type"), Sp, Close, Sp, Comma, Sp,
                    OpenBracket, Sp, Named("Fintype"), Sp, Open, Sp, F.Id("V"), Sp, Close, Sp, CloseBracket, Sp,
                    Forall, Sp, Open, Sp, F.Id("G"), Sp, Colon, Sp, Named("SimpleGraph"), Sp, Open, Sp, F.Id("V"), Sp,
                    Close, Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, F.Id("r"), Sp, F.Id("M"), Sp, Colon, Sp,
                    Mathbb, Sp, Grp(F.Id("N")), Sp, Close, Sp, Comma, Sp, Forall, Sp, Open, Sp, Varepsilon, Sp,
                    Kappa, Sp, Colon, Sp, Mathbb, Sp, Grp(F.Id("Q")), Sp, Close, Sp, Comma, Sp, Named("IsTree"), Sp,
                    Open, Sp, F.Id("G"), Sp, Close, Sp, Land, Sp, D(0), Sp, Leq, Sp, Varepsilon, Sp, Leq, Sp, D(1), Sp,
                    Land, Sp, D(0), Sp, Leq, Sp, Kappa, Sp, Leq, Sp, D(1), Sp, Land, Sp, Named("card"), Sp, Open, Sp,
                    F.Id("V"), Sp, Close, Sp, Eq, Sp, Open, Sp, D(2), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp,
                    F.Id("M"), Sp, Close, Sp, Plus, Sp, Varepsilon, Sp, Close, Sp, Land, Sp, D(0), Sp, Leq, Sp,
                    Open, Sp, F.Id("r"), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, Kappa, Sp, Close, Sp,
                    Close, Sp, Leq, Sp, Open, Sp, F.Id("M"), Sp, Cdot, Sp, Open, Sp, F.Id("M"), Sp, Plus, Sp,
                    Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Implies, Sp, Exists, Sp, F.Id("c"), Sp,
                    Colon, Sp, F.Id("V"), Sp, Comma, Sp, D(0), Sp, Leq, Sp,
                    new Formula.Subscript(Sum, Grp(F.Id("x"), Sp, InMacro, Sp, F.Id("V"))), Sp, Named("capCharge"), Sp,
                    Open, Sp, Open, Sp, F.Id("r"), Sp, Cdot, Sp, Open, Sp, F.Id("r"), Sp, Plus, Sp, Kappa, Sp,
                    Close, Sp, Close, Sp, Comma, Sp, Open, Sp, F.Id("M"), Sp, Cdot, Sp, Open, Sp, F.Id("M"), Sp,
                    Plus, Sp, Varepsilon, Sp, Minus, Sp, Kappa, Sp, Close, Sp, Close, Sp, Comma, Sp,
                    Named("centeredHeight"), Sp, Open, Sp, F.Id("G"), Sp, Comma, Sp, F.Id("c"), Sp, Comma, Sp,
                    F.Id("x"), Sp, Close, Sp, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Choose a transmission minimizer. Its outgoing cuts are at most half the tree order. "
                        + "Induction on the cut sizes combines child charges using the split bound. Each arm at "
                        + "the root contributes at least zero."))),
                DescribeRole.Theorem))));
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
}

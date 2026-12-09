using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class RationalDistanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact total variation of the rational tables",
        H("Exact total variation of the rational tables"),
        Blocks(Describe.Lean(
            DescribeId.Create("unbounded-child-variation"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance.indexed_variation"),
            H("Exact total variation of the rational tables"),
            StatementSource.FromAuthor(Disp(Equal(Call("totalVariation", Call("p", DefinitionDsl.Id("k")), DefinitionDsl.Id("pLimit")),
                Add(Call("delta", DefinitionDsl.Id("k")), new Formula.Power(Call("delta", DefinitionDsl.Id("k")), Num(2)))))),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Here p(k) is the real cast of rationalTable k and pLimit is parameterTable 0. Set δ(k) = 1/(4k+2). Break the 64 cells into four diagonal blocks and twelve off-diagonal blocks. The signs of their differences give the formula. " +
                "[Retained-child derivation](https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7427339256)"))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("unbounded-child-convergence"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance.variation_converges"),
            H("Convergence in total variation"),
            StatementSource.FromAuthor(Disp(Equal(Call("limitAsIndexGrows", Call("totalVariation", Call("p", DefinitionDsl.Id("k")), DefinitionDsl.Id("pLimit"))),
                Num(0)))),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The index parameter tends to zero, so the computed distance tends to zero."))),
            DescribeRole.Theorem))));
}

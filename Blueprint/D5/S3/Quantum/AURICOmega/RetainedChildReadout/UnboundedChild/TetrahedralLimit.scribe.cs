using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class TetrahedralLimitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One child level realizes the tetrahedral limit",
        H("One child level realizes the tetrahedral limit"),
        Blocks(Describe.Lean(
            DescribeId.Create("unbounded-child-tetrahedral-limit"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralLimit.tetrahedral_limit"),
            H("One child level realizes the tetrahedral limit"),
            StatementSource.FromAuthor(Disp(Call("attainableWithChildLevels", DefinitionDsl.Id("pLimit"), Num(1)))),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The limiting table pLimit is parameterTable 0. The limiting factors are the four tetrahedral Bloch projectors and their complements. " +
                "[Retained-child derivation](https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7427339256)"))),
            DescribeRole.Theorem))));
}

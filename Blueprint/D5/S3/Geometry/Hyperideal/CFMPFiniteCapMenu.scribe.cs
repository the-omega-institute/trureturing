using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal;
internal sealed class CFMPFiniteCapMenuDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Forced promotions in finite edge cap menus",
        H("Forced promotions in finite edge cap menus"),
        Blocks(
            Describe.Lean(DescribeId.Create("exact-cap-certificate"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/CFMPFiniteCapMenu.forcedPassingIsLeast"),
                H("Forced promotions in finite edge cap menus"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At any failing owner, a passing upper assignment must promote that owner if its score is antitone in transverse choices with its own cap held fixed. Iterating from the bottom gives the unique least successful assignment or a contradiction at a menu ceiling."))),
                DescribeRole.Theorem))));
}

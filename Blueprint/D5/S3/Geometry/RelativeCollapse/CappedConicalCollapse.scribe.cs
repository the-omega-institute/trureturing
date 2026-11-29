using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.RelativeCollapse;

internal sealed class CappedConicalCollapseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative elementary collapse of a capped conical attachment",
        H("Capped conical collapse"),
        Blocks(Describe.Lean(
            DescribeId.Create("capped-conical-collapse-sequence"),
            DeclarationHandle.Create("D5/S3/Geometry/RelativeCollapse/CappedConicalCollapse.exists_sequence"),
            H("A capped conical attachment collapses onto the old complex"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let the incoming block contain a core closed under adjoining an apex. "
                    + "A support contains the apex and all common vertices. For every incoming face, "
                    + "adjoining the apex to its intersection with the support gives an old face.")),
                Paragraph(Text("Every incoming face outside the core contains a mark absent from the old "
                    + "complex and the core. The incoming cofaces of each mark lie in its cap, and "
                    + "no cap contains another cap's mark. Each cap has a pivot outside its mark.")),
                Paragraph(Text("Toggle each cap's pivot along the exterior faces containing its mark. "
                    + "This collapses the union to the old complex together with the core. Then toggle "
                    + "the common apex on the exterior core faces. The augmented trace condition "
                    + "ensures that erasing the apex leaves a nonempty exterior face. Composing the "
                    + "two sequences collapses the union onto the old complex."))),
            DescribeRole.Theorem))));
}

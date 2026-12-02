using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class DynamicConeTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extending both colours across a cone",
        H("Extending both colours across a cone"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("the-child-trace-gives-two-relative-fences"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/DynamicConeTrace.dynamic_extension"),
                H("The child trace gives two relative fences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Keep the old colours and classify each new face by its trace. Adjoining the apex and then intersecting with the shared support contracts blue into the old blue region. The same two comparisons contract red into the old red region together with the defective traces."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("old-contacts-at-the-largest-defect-give-an-exact-test"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/DynamicConeTrace.relative_red_iff"),
                H("Old contacts at the largest defect give an exact test"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("A relative endpoint has to send the largest defect above every old red contact. Conversely, intersect a common upper bound with the largest defect and use it as the endpoint for every new trace."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unions-of-contacts-give-an-exact-test-for-several-defects"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/DynamicConeTrace.relative_fence_iff_old_cofaces_of_contacts"),
                H("Unions of contacts give an exact test for several defects"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("When every defective trace contains an old red contact, the union of its contacts is the canonical candidate for a decreasing row. The row exists precisely when each such union lies in an old face."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("the-old-marks-can-contract-both-gate-contacts"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/DynamicConeTrace.categorical_of_old_mark_contacts"),
                H("The old marks can contract both gate contacts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Take the union of the old minimal red marks below an input face. The row is decreasing and lands in the old red region when the marks below each defective trace have a common old coface. This contracts the entire red region even in some cases where fixing every old red face prevents a fold."))),
                DescribeRole.Theorem))));
}

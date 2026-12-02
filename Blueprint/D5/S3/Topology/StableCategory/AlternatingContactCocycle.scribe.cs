using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class AlternatingContactCocycleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Alternating contacts under ordinary subdivision",
        H("Alternating contacts under ordinary subdivision"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("alternating-contacts-produce-a-nonexact-cocycle"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/AlternatingContactCocycle.exists_nonexact_of_alternating_contacts"),
                H("Alternating contacts produce a nonexact cocycle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Use the zero potential on one region and the indicator of one component pair on the other. The edge values agree on the overlap. A global potential would give four incompatible equalities around the contacts."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-cochain-exactness-survives-subdivision"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/AlternatingContactCocycle.exactness_iteratedAmbient"),
                H("Edge cochain exactness survives ordinary subdivision"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Read the old weight along each bisected edge. The triangle equations allow its two endpoint terms to be evaluated at any containing simplex. An old vertex potential then extends to a well-defined potential on every nonempty face."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("an-exact-complex-excludes-alternating-component-contacts"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/AlternatingContactCocycle.no_alternating_contacts_of_exactness"),
                H("An exact complex excludes alternating component contacts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("A subcomplex cover assigns every triangle to a piece containing all its edges. The cochain witness and exactness contradict simultaneous component separation."))),
                DescribeRole.Theorem))));
}

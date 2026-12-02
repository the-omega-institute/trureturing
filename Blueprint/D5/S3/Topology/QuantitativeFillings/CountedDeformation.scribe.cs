using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuantitativeFillings;

internal sealed class CountedDeformationDocument : IScribeDocumentDefinition
{
    private static AssessedProvenance Source => AssessedProvenance.FromLiterature(
        LibraryNoteRef.Create("D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite path certificates count genuine triangles and allow free backtracking and stutters.",
        H("Counted relative deformations of actual face paths"),
        Blocks(
            Describe.Lean(DescribeId.Create("counted-deformation"),
                DeclarationHandle.Create("D5/S3/Topology/QuantitativeFillings/CountedDeformation.Deformation"),
                H("Finite counted certificates"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("Vertices are singleton faces of the given complex. Mathlib quiver paths store a proof of the actual edge face at every step, including repeated endpoints. A certificate is the finite contextual closure of stutter deletion, backtrack deletion and triangle replacement, with both directions allowed. Only a triangle with three distinct vertices costs one. The natural index adds under composition; intermediate path lengths have no bound."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("counted-path-cancel"),
                DeclarationHandle.Create("D5/S3/Topology/QuantitativeFillings/CountedDeformation.cancel"),
                H("Free cancellation of a complete path"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("Every finite path followed by its reverse contracts with zero genuine triangles. Induction removes the last edge and its reverse inside the remaining path context."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("counted-relative-replacement"),
                DeclarationHandle.Create("D5/S3/Topology/QuantitativeFillings/CountedDeformation.replace"),
                H("A short comparison loop supplies a relative replacement"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("Let p and q have the same prescribed endpoints. If p followed by the reverse of q contracts using n genuine triangles, then p deforms to q with exactly that count. Insert the free reverse-q/q backtrack after p, apply the supplied contraction before q, and retain both endpoints. This is the relative replacement used when short member loops replace segments in a larger source path."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("counted-conjugate"),
                DeclarationHandle.Create("D5/S3/Topology/QuantitativeFillings/CountedDeformation.conjugate"),
                H("Conjugating a loop preserves contraction cost"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("A contraction of a based loop can be placed between a path c and its reverse. The final c/reverse-c path cancels freely, preserving the original triangle count."))),
                DescribeRole.Theorem))));
}

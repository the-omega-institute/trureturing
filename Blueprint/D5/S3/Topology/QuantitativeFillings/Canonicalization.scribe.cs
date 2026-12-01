using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuantitativeFillings;

internal sealed class CanonicalizationDocument : IScribeDocumentDefinition
{
    private static AssessedProvenance Source => AssessedProvenance.FromLiterature(
        LibraryNoteRef.Create("D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Canonicalizing finite source loops", H("Canonicalizing finite source loops"),
        Blocks(Describe.Lean(DescribeId.Create("canonicalization-canonical-loop"),
                DeclarationHandle.Create("D5/S3/Topology/QuantitativeFillings/Canonicalization.canonical_loop"),
                H("At most three R per source edge"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("A cover of all actual edges, including singleton edges and therefore all vertices, yields, for every source loop p of length n, an indexed nerve loop Q of length at most n and a path C from the source base to its member center. The source loop deforms to C followed by the canonical lift of Q and the reverse of C at cost at most 3 R n. One short member loop replaces each source edge at cost at most R; two short member loops replace each cyclic transition at cost at most 2 R. The zero-length source loop uses a member containing its singleton edge and is handled by free cancellation. Endpoint membership for an edge in a member follows from the subcomplex face condition. This theorem imposes no global connectedness, finiteness or intermediate-length bound."))), DescribeRole.Theorem))));
}

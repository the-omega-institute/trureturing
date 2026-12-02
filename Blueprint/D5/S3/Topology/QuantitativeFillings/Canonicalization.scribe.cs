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
                Blocks(Paragraph(Text("Let nonempty actual subcomplexes cover all actual edges, including singleton edges and therefore all vertices. Assume intrinsic member paths of length at most D1, intrinsic pair-intersection paths of length at most D2, and ambient contractions costing at most R genuine triangles for supported member loops up to length 2 D1 + 2 D2 + 1. Fix the resulting canonical member centers and lifts. Every source loop p of length n then has an indexed nerve loop Q of length at most n and a path C from the source base to its member center. The source loop deforms to C followed by the canonical lift of Q and the reverse of C at cost at most 3 R n.")),
                    Paragraph(Text("One short member loop replaces each source edge at cost at most R; two short member loops replace each cyclic transition at cost at most 2 R. The zero-length source loop uses a member containing its singleton edge and is handled by free cancellation. Endpoint membership for an edge in a member follows from the subcomplex face condition. There is no global connectedness, finiteness or intermediate-length assumption."))), DescribeRole.Theorem))));
}

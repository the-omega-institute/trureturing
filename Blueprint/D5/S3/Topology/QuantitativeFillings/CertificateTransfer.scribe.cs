using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuantitativeFillings;

internal sealed class CertificateTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite counted-nerve filling transfer", H("Finite counted-nerve filling transfer"),
        Blocks(Describe.Lean(DescribeId.Create("certificatetransfer"),
            DeclarationHandle.Create("D5/S3/Topology/QuantitativeFillings/CertificateTransfer.counted_nerve_filling_transfer"),
            H("Finite counted-nerve filling transfer"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create(
                "D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic")),
            Blocks(Paragraph(Text("For an indexed cover of all actual edges by nonempty subcomplexes, with singleton edges supplying vertex coverage, choose member-center paths of length at most D1 and pair-intersection paths of length at most D2. Native member loops of length at most 2 D1 + 2 D2 + 1 have contractions with at most R genuine triangles. There exist canonical source lifts, chosen before the source loop, such that every source loop p of length n has a nerve loop Q without stutters and of length at most n, a source connector C, and a deformation to C/lift(Q)/reverse(C) costing at most 3 R n. For every natural a, a supplied finite contraction of that very Q costing at most a yields a contraction of p costing at most 3 R (n+a). R=0 and n=0 are included. The theorem imposes no global finiteness or connectivity and asserts no zero-times-infinite-area convention."))), DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Comparability;

internal sealed class IntervalInterpolationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bilinear interpolation of signed interval counts yields an accepted discrete path along each long maximal chain.",
        H("Equal-height rounding on a maximal chain"),
        Blocks(Describe.Lean(DescribeId.Create("maximal-chain-recovery"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Comparability/IntervalInterpolation.recoverLongChain_of_bilinear"),
            H("The long maximal-chain recovery succeeds"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/GraphInvariants/bourneufetal2026cliqueaggregation")),
            Blocks(Paragraph(Text("Let p be positive, let the chain have c+1 vertices with c≥(2p+3)p, and let a duplicate-free ranking contain all its vertices. Assume that the Boolean order is irreflexive and transitive, that the chain is increasing, and that it is maximal in the ranking. The direct interval-count recovery returns a height h in [2p+2, ranking length), an accepted path of p steps, and the prescribed union of padded intervals and endpoints. Every chain vertex belongs to this union.")),
                Paragraph(Text("Extend the signed count table by bilinear interpolation on each cell. This extension is continuous and antisymmetric and respects interval inclusion. An equal-height division has one piece containing enough chain indices to force common height at least 2p+2. Adjacent vertices have empty open interval by maximality. Positive height therefore prevents the rounded cuts from crossing. The floor and ceiling counts bracket the height, which can then be rounded upward to an admissible integer. [Section 6](https://arxiv.org/html/2612.27179v1#S6)"))),
            DescribeRole.Theorem))));
}

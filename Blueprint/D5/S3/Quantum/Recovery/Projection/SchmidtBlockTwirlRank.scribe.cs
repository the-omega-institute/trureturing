using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;

internal sealed class SchmidtBlockTwirlRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Native finite scalar and dependent-coordinate quadratic-form theorems. The group-representation attachment and the trace-norm minimax formula are written mathematics, not statements of these Lean declarations.",
        H("Exact finite Schmidt-block order constant, explicit extremizer and ancillary dimension profile"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-amplitude-upper"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_upper"),
                H("Weighted complex amplitude inequality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive amplitudes a_i and weights d_i, bounds squared norm of the weighted complex sum by the sum of d_i times the weighted squared norms."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weighted-amplitude-attained"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_attained"),
                H("Sharp weighted amplitude witness"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The real-valued witness with coordinates d_i/a_i attains the bound for positive amplitudes and dimensions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weighted-amplitude-optimal"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.weighted_amplitude_optimal"),
                H("Exact optimal amplitude constant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a nonempty finite support with positive amplitudes and dimensions, all complex inputs satisfy the bound with constant C exactly when C is at least the sum of the dimensions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("average-overlap-loss"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.average_overlap_loss"),
                H("Worst loss from average overlap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the overlap sum is at most the cardinality times the reciprocal of R, one support element has complementary loss at least one minus that reciprocal."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("profile-rank-mono"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.profileRank_mono"),
                H("Ancillary rank monotonicity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite rank profile formed by the sum of d_i times min(d_i,m_i k) is monotone in reference dimension k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("profile-rank-saturated"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.profileRank_saturated"),
                H("Exact ancillary rank saturation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive dimensions on the finite support, the profile equals the sum of squared dimensions exactly when each multiplicity-reference dimension is at least the corresponding dimension."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-q-nonneg"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockQ_nonneg"),
                H("Nonnegative twirled block form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal diagonal block quadratic form is nonnegative for all dependent complex block coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-upper"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_upper"),
                H("Pure form bounded by twirled block form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive amplitudes and dimensions, the squared pure amplitude is bounded by the literal diagonal twirled form times the sum of the block dimensions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-witness-p"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockWitness_P"),
                H("Sparse witness pure evaluation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The distinguished-coordinate sparse vector with entries d_i/a_i gives pure quadratic form exactly the square of the sum of the dimensions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-witness-q"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.blockWitness_Q"),
                H("Sparse witness twirled evaluation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same sparse vector gives the twirled quadratic form exactly the sum of the dimensions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-optimal"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_optimal"),
                H("Exact literal Schmidt-block order constant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonempty finite support with positive amplitudes and dimensions, the universal quadratic-form comparison holds exactly when its real coefficient is at least the sum of the dimensions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-trace"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.block_trace"),
                H("Exact trace of diagonal blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under positive block dimensions the sum of all diagonal entries equals the original sum of squared amplitudes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("uniform-block-q"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank.uniform_blockQ"),
                H("Uniform twirled support form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If every diagonal block entry is 1/R, its quadratic form is exactly the total squared coordinate norm divided by R."))),
                DescribeRole.Theorem))));
}

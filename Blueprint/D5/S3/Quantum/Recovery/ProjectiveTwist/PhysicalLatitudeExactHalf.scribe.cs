using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class PhysicalLatitudeExactHalfDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact half feasibility in the original rank-two latitude",
        H("Exact half feasibility in the original rank-two latitude"), Blocks(
            Describe.Lean(DescribeId.Create("physical-latitude-rank-one-half-certificate"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.rank_one_half_certificate"),
                H("Unit two-spinor companion with rank-one slack at one half"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For real latitude parameter s with s squared at most one half, explicit complex two-component spinors have the original unit diagonals. The actual calibrated matrix at one half is exactly half an outer product of a flat unit-modulus vector, including both endpoint signs and the balance point."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-latitude-rank-two-exact-half"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.rank_two_exact_half"),
                H("One half is feasible throughout the stated latitude interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rank-one calibrated matrix is positive on every complex test vector, so the original physical feasibility predicate holds at one half without an upper error term. This does not assert optimality, a matching lower bound, or a settlement of general resource recovery."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quarter-latitude-strictly-below-half"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.quarter_latitude_below_half"),
                H("The original quarter latitude admits an exact value below one half"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Rational unit spinors and four positive LDL weights prove feasibility of 99/200 at b=1/4 for the literal calibrated source. This is a single point outside the near-balance interval, not an optimality theorem."))), DescribeRole.Theorem))));
}

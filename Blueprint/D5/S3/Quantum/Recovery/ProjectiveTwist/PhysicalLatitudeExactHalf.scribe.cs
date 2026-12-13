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
                Blocks(Paragraph(Text("Rational unit spinors and four positive LDL weights prove feasibility of 99/200 at b=1/4 for the literal calibrated source. This is a single point outside the near-balance interval, not an optimality theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-cross-energy"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.cross_energy"),
                H("The parity-sector cross entries preserve squared energy up to scale"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the normalized pair sum and difference basis, the two complex linear cross entries have total squared modulus equal to the input total times (1+s squared) squared."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-competitive-phase"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.competitive_phase"),
                H("The competitive phase is constrained to one side"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive branch parameter s and a companion with t at most one half, the written Gram compression supplies the stated scalar inputs. At balance, every limiting competitive phase is in the closed right semicircle. The physical compression and limiting argument are written, not this Lean endpoint."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-cubic-deficit"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.cubic_deficit"),
                H("Two Gram-sector estimates enforce a cubic deficit"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 0<s<=1/3, the written original-matrix adapter gives t >= 1/2 - s^3(2-s)/(1-s)^2. Lean checks the scalar conclusion from the listed sector inequalities, not the adapter, nor sharpness or general RT."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-cross-unsaturation"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.unsaturated_cross"),
                H("Both cross blocks cannot simultaneously saturate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The native conclusion uses a scalar squared-norm bound. The written application excludes a block-diagonal competitive rank-two companion for 0<s<=1/8 after ruling out a zero diagonal sector."))), DescribeRole.Theorem))));
}

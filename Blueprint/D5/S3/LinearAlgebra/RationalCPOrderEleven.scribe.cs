using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;
internal sealed class RationalCPOrderElevenDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "RationalCPOrderEleven", H("An exact order-eleven rational complete-positivity obstruction"), Blocks(
            Paragraph(Text("The explicit order-eleven integer matrix compresses the cycle-and-event covariance construction of Schubr, Quadratic fields in weighted and ordinary completely positive factorizations (28 December 2026, DOI 10.5281/zenodo.25738220). The module verifies nonexistence of every finite-width nonnegative rational Gram decomposition, not just one failed factor search. The real nonnegative factor witness, rank and width claims are separate written and exact-replay results. The general rational complete-positivity conjecture had already been disproved, so this smaller order is not a second general conjecture settlement.")),
            Describe.Lean(DescribeId.Create("witness"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderEleven.witness"),
                H("Literal order-eleven integer-valued rational Gram target"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The eleven coordinates are the two event rows, six cycle rows, and three response rows. All entries are exact rationals; no decimal approximations occur."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("witness-parity-null"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_parity_null"),
                H("The actual parity nulls hold on every factor atom"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Expanding the literal Gram gives zero squared norms for both parity nulls. Hence every finite rational Gram representation satisfies both row identities at every column."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("witness-cycle-branch"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_cycle_branch"),
                H("Exact alternating covariance of the two masked cycle branches"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal nonadjacent zero moments force products to vanish columnwise for nonnegative factors. Conditional event masks and both parity nulls derive the six-cycle alternating edge masses, with no restriction on factor width."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("witness-mask-response"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_mask_response"),
                H("Literal response moments survive branch masking"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original matrix cross moments are preserved by the matching event masks because inactive responses vanish on the opposite event and all cycle coordinates vanish when both events vanish."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-covariance-impossible"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderEleven.rational_covariance_impossible"),
                H("The two covariance forms require an irrational parameter"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonnegative quadratic forms on rational test vectors force a positive scalar with square three sixteenths, contradicting the irrationality of the square root of three."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-rational-gram"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderEleven.no_rational_gram"),
                H("No finite nonnegative rational Gram of the literal matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An arbitrary finite nonnegative rational factor of the literal target yields the two exact covariance forms by sum-of-squares positivity, and therefore an impossible rational scalar. This kernel theorem is the arbitrary-width nonfactorization half; the real-factor witness is supplied separately in the written proof and exact rational-pair replay."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-nonnegative-rational-matrix-factor"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderEleven.no_nonnegative_rational_matrix_factor"),
                H("No nonnegative rational matrix factor of any finite width"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The standard mathlib matrix multiplication formulation states that every entrywise nonnegative rational matrix with eleven rows and any finite column type has Gram product different from the target. This reduces the actual product entries to the verified arbitrary-width Gram statement."))), DescribeRole.Theorem)
        )));
}

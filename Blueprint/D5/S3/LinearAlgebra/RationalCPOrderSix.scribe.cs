using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;
internal sealed class RationalCPOrderSixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "RationalCPOrderSix", H("Order-six rational complete-positivity obstruction"), Blocks(
            Paragraph(Text("The explicit six-by-six positive integer matrix has a real nonnegative Gram factor. Every finite rational nonnegative Gram factorization would yield a signed twisted matrix annihilating both kernel columns, yet its opposite coefficient is irrational. No width or minimality assumption is imposed.")),
            Describe.Lean(DescribeId.Create("zero-arc-kernel"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSix.zero_arc_kernel"),
                H("Actual signed zero-arc kernel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The local Gram identity forces both real lifted kernel equations for every zero factor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("real-gram-exists"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSix.realGram_exists"),
                H("Actual real nonnegative Gram factor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal matrix has a twelve-column ordinary real nonnegative factor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exposure"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSix.exposure"),
                H("Exact zero copositive pairing"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal rational matrix has zero pairing with the actual copositive matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gram-exposure-atoms"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSix.gram_exposure_atoms"),
                H("Every factor is an exposed zero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any finite nonnegative real Gram factorization forces each individual factor into the copositive zero set."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-rational-gram"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSix.no_rational_gram"),
                H("Unrestricted finite rational obstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("No arbitrary finite-index nonnegative rational Gram factorization exists."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-nonfactorization"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSix.rational_nonfactorization"),
                H("No rational factor of any width"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal order-six matrix is not the nonnegative rational Gram of any finite number of columns."))), DescribeRole.Theorem)
        )));
}

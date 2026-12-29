using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenSignedSiblingExtractionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenSignedSiblingExtraction", H("Exact signed sibling coefficient and evaluation extraction"), Blocks(
            Describe.Lean(DescribeId.Create("permuted-weight-refinement"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.permuted_weight_refinement"),
                H("Permuted literal signed refinement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected mod-five signed weight refinement is preserved under any supplied sibling permutation of Fin p. The construction of the actual Teichmüller orbit permutation remains written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-coefficient-refinement"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_coefficient_refinement"),
                H("Signed coarse coefficient equals the sum of the fine ones"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the explicitly supplied cell residues, sibling permutations and tame factors, the literal coarse coefficient from the protected signed weight is exactly the sum of the corresponding literal fine coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sibling-monomial-coeff"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.sibling_monomial_coeff"),
                H("Prime-power coefficient at the sibling horizon"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The coefficient at p to the r in the shifted power of exponent a plus j times p to the r, for a below that horizon, is j in characteristic p. This uses the protected cyclotomic-power identity and is not a supplied Lucas congruence."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-sibling-lucas"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_lucas"),
                H("Literal signed weighted sibling coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The signed sibling polynomial built from the actual protected weight and supplied finite coordinates has its coefficient at the coarse prime-power horizon equal to the weighted fine sibling moment. Actual characteristic-series and golden field attachment are written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-sibling-evaluation"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_evaluation"),
                H("Exact square-zero coarse evaluation correction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the stated unit-power increment, square-zero and annihilation identities, the fine signed evaluation equals the actual coarse signed evaluation plus the increment times the weighted sibling moment. Both signed row constructions are literal and their equality uses the protected signed distribution law."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-sibling-normalized-eval"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_normalized_eval"),
                H("Normalized prime-power finite evaluation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the residue ring of modulus p to the r plus two, the fine evaluation differs from the coarse evaluation by p to the r plus one times the actual weighted sibling moment, given the explicit normalized prime-power increment. The original Fibonacci p-adic evaluation, actual Teichmüller coordinate input, analytic preparation, conductor and normality implications remain written, not conclusions of this native theorem."))), DescribeRole.Theorem))));
}

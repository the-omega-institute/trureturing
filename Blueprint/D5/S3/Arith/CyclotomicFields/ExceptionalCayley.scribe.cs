using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class ExceptionalCayleyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exceptional three-adic Cayley powers and gap centers",
        H("Exceptional three-adic Cayley powers and gap centers"), Blocks(
            Describe.Lean(DescribeId.Create("exceptional-cayley-raw-tower"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ExceptionalCayley.rawTower_threshold"),
                H("The raw cube tower remembers exactly the initial jump"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cubing the literal integer pair for one plus the formal quadratic generator first produces odd coefficient three plus the Cayley coefficient. Every further raw cube adds exactly one three-adic digit. The divisibility statement includes saturation and needs no choice of a modular representative."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exceptional-cayley-center"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ExceptionalCayley.primitive_center_isometry"),
                H("Primitive gap centers retain exactly the coefficient congruences"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cross multiplication extracts the coefficient difference times factors that are units modulo three. The resulting isometry holds at every prime-power precision. Finite unlabelled orbit fibers and arithmetic realization in an ideal class group are separate steps."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exceptional-cayley-fixture"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ExceptionalCayley.primitive_gap_digit_fixture"),
                H("Two exceptional coefficients have different primitive center digits"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Coefficients six and fifteen have the same valuation-one unit square class and equal initial jump depth, yet the corresponding centers differ modulo twenty-seven."))), DescribeRole.Theorem))));
}

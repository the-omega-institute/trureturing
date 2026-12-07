using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPActualLowerMarginDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact lower margins on the mixed-cap carrier",
        H("Exact lower margins on the mixed-cap carrier"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-actual-owner-least-guard-margin"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_owner_least_guard_margin"),
                H("Every full-turn owner lies above its exact dyadic lower face"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The shared coordinate is the original raw cosh edge coordinate. The exact sector degree selects the least guard exponent; comparing it with the full turn and the monotone rational floor excludes the closed lower interval. This is a statement about solutions, not an existence assertion."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-actual-all-owners-lower-margin"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_all_owners_margin"),
                H("All owner coordinates are strictly above one plus one over 16384"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The proof uses the literal mixed-cap inventory of the 160-tetrahedron carrier and corrected face-cofactor angles. It preserves repeated incidences as actual sector multiplicities."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-actual-six-owner-lower-margin"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_degree_six_margin"),
                H("A degree-six full-turn owner is strictly above seventeen over sixteen"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The improved bound uses the actual degree, not a rational approximation of an angle. It does not assert an end-to-end hyperbolic metric or CFMP in general."))),
                DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPGenuineFullTurnCollarDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual genuine hyperideal collars and bounded owner-star extension",
        H("Actual genuine hyperideal collars and bounded owner-star extension"), Blocks(
            Describe.Lean(DescribeId.Create("actual-wide-collar"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPGenuineFullTurnCollar.actual_wide_collar"),
                H("Wide-selected collar for every prescribed raw length"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every raw value between five and twenty-eight the actual Gram polynomial has a boundary strictly inside the common interval. The protected selected angle is pi at the boundary, and all six angles are open and the Gram positive on the upper side."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-narrow-collar"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPGenuineFullTurnCollar.actual_narrow_collar"),
                H("Narrow-selected collar for every prescribed raw length"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The second actual Gram factorization has an interior zero for every selected raw length in the same interval. The distinguished third angle is zero at this boundary and the packet has positive Gram and all strict open angles after crossing it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-selected-sine-square"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPGenuineFullTurnCollar.actual_selected_sine_square"),
                H("Exact actual sine square from the physical Gram"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected face numerator and Gram gap identity gives the exact squared sine of the actual selected arccos angle, as the Gram value times its rational cofactor coefficient. No asymptotic replacement is used."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-narrow-cofactor-ratios"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPGenuineFullTurnCollar.actual_narrow_cofactor_ratios"),
                H("Exact narrow-packet cofactor ratio expressions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nonselected physical coefficient ratios reduce to the three rational expressions in the selected raw value and the two actual face cofactors of the narrow collar."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-narrow-cofactor-interval"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPGenuineFullTurnCollar.actual_narrow_cofactor_interval"),
                H("Exact rational interval reduction for the narrow collar"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Monotonicity of the positive physical face polynomial gives an exact rational upper bound on each of the three actual narrow-packet cofactor ratios from any containing raw box. The full fixed interval census and uniform arcsine collar estimate remain independently checked written mathematics."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-genuine-owner-error-extension"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPGenuineFullTurnCollar.actual_genuine_owner_error_extension"),
                H("Actual finite owner-star extension with bounded genuine angle errors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the stated uniform genuine collar control, the actual minimum owner degree permits exact balancing of the incoming positive angular error using fresh wide and narrow roles. Each genuine child packet preserves the assigned raw value and all angle errors remain positive and bounded by the same cap, with the complete owner angle sum exactly two pi. The actual uniform collar supplier and infinite incidence-tree recursion remain separate written proofs; bounded lengths do not assert uniformly bounded distance from flat geometry, and this is not a face-pairing topological cover."))), DescribeRole.Theorem))));
}

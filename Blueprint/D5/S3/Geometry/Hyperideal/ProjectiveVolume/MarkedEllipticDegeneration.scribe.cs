using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class MarkedEllipticDegenerationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Peripheral degeneration and the commuting longitudinal correction",
        H("Peripheral degeneration and the commuting longitudinal correction"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-cusp-elliptic-plane-fixed-point"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.positive_rotation_has_hyperbolic_fixed_point"),
                H("The two nearby faces meet at a genuine hyperboloid point"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The pair of spacelike reflections preserves the Lorentz form and has a common timelike fixed point at the reciprocal light-cone coordinates. Its finite word has the marked parabolic limit, but it does not by itself give a simultaneous flat peripheral family."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-peripheral-powered-elliptic-commutator"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.powered_commutator_coordinate"),
                H("The commutator remembers both degeneration parameters"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An exact two-by-two recurrence for all powers of the old face pair gives a single entry of its difference of products with the polar pair. The difference is the product of the two reduced rotation coefficients and the sum of the approach parameters."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-no-two-elliptic-peripheral-lift"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.nonempty_old_word_cannot_be_commuting_torus_lift"),
                H("No nonempty old word commutes with the second elliptic pair near the cusp"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The powered rotation coefficient tends to four times the old winding count. Hence two independent small strictly positive rates always give a nonzero commutator in the frozen opposite-pair chart. A commuting zero-angle limit cannot justify prelimit torus descent."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cusp-commuting-longitudinal-correction"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.longitudinal_commutes_with_old_word"),
                H("The complementary longitudinal boost commutes with every old winding"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The old rotation changes the transverse block only. In the complementary time-axis block, an explicit rational boost commutes with all powers of the old pair. The Lorentz identity and absence of a future timelike fixed point for the nonzero boost are separate native facts."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cusp-commuting-marked-limit"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.commuting_word_has_joint_marked_limit"),
                H("The commuting word has the required old-polar marked parabolic limit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The joint limit allows the Cayley parameter and the radial parameter to approach their base values without a rate restriction, even with varying input point. This certifies the nearby marked Lorentz model, not coincidence with the actual finite-angle seam transports of the global carrier."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-marked-peripheral-first-order-speed"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.normalized_peripheral_speed_ratio"),
                H("The normalized longitudinal to winding coefficient tends to inverse winding"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same transverse normalization cancels between the two block entries; the scalar ratio tends to one over the winding count. Translating this scalar into geometric rapidity and angle uses their local hyperbolic-sine and sine branches, and transferring it to the actual seam carrier is not claimed."))), DescribeRole.Theorem))));
}

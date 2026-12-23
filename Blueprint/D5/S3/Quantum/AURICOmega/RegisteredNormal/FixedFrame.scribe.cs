using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RegisteredNormal;

internal sealed class RegisteredNormalFixedFrameDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The centered fixed-frame probe dot reads the oriented moment of a registered normal return.",
        H("Fixed analyzers for registered normal returns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-frame-displacement-dot"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.fixed_frame_displacement_dot"),
                H("The fixed analyzer reads the symmetric and oriented terms"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Expand the Hamilton commutator multiplied by the conjugate of the right quaternion. Its scalar coordinate vanishes. Its imaginary coordinates give a symmetric mixed moment and a signed volume multiplied by the real coordinate of the right quaternion.")),
                    Paragraph(Text("Left multiplication by the starting normal scales the dot by its squared norm."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("displacement-gram-eq-neg-symmetric"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.displacement_gram_eq_neg_symmetric"),
                H("The displacement Gram gives the symmetric part"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum of the two directed dots multiplied by the negative squared right norm equals the corresponding displacement Gram entry. This is the expansion of the Gram of the difference between rescaled conjugation and the rescaled identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("centered-displacement-dot"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.centered_displacement_dot"),
                H("Centering leaves the signed volume in cleared units"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiply the directed dot by twice the squared right norm and add the mixed displacement Gram entry. The two symmetric terms cancel. The remaining signed volume has coefficient four times the squared right norm times the real coordinate of the right quaternion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("registered-fixed-frame-displacement"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_displacement"),
                H("The cleared closed-word displacement stays in the starting frame"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Closed-word registration moves the left product through the starting normal. Subtracting the rescaled input gives the same cleared conjugation displacement for every probe in that frame."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("registered-fixed-frame-centered"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_centered"),
                H("A fixed analyzer and a Gram entry determine the centered signed reading"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use the same starting normal to prepare the probe and analyzer. The two measured dots carry the same squared starting norm, so the centered identity for cleared quaternion displacements applies directly.")),
                    Paragraph(Text("The polynomial identity includes zero guard and singular norm."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("registered-fixed-frame-centered-cyclic"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_centered_cyclic"),
                H("Positive cyclic fixed analyzers give the three signed coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The ordered probe and analyzer pairs (j, k), (k, i), and (i, j) read the x, y, and z coordinates of the right quaternion, respectively, each multiplied by the same coefficient. When this coefficient is nonzero, division recovers the signed coordinates."))),
                DescribeRole.Theorem))));
}

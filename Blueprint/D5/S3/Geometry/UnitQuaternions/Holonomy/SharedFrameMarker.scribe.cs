using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy;

internal sealed class SharedFrameMarkerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cyclic marker in the same trial as a signed edge half turn.",
        H("A cyclic marker and a signed edge half turn"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shared-marker-path-law"),
                DeclarationHandle.Create(Module + "identical_path_laws"),
                H("Path-only indistinguishability"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two opposite signed half turns on any coordinate-edge pair give the same probability to every event of transported path matrices. The frame is chosen by eight equiprobable tickets, two for the identity and one for each of the six oriented coordinate quarter turns."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-marker-path-masses"),
                DeclarationHandle.Create(Module + "path_mass_profile"),
                H("The six path outcomes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two original edge orientations each have probability one quarter. The four orientations on the other two edges each have probability one eighth. This accounts for all the mass for either input."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-marker-score-sign"),
                DeclarationHandle.Create(Module + "scalar_is_sign"),
                H("The score for arbitrary frame draws"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every transported cyclic marker has zero diagonal and one nonzero entry of magnitude one on each unordered off-diagonal pair. The half turn has two symmetric entries on its edge. Exactly one contributes to the Frobenius score, so the score is plus or minus one for every choice of the two draws."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-marker-shared-score"),
                DeclarationHandle.Create(Module + "shared_score"),
                H("The score in a shared draw"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When marker and half turn share a sampled frame, orthogonal invariance makes the Frobenius inner product equal to the original edge sign."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-marker-score-law"),
                DeclarationHandle.Create(Module + "positive_score_mass"),
                H("The scalar score law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The scalar is a fair sign when the two frames are drawn independently, allowing accidental equality. Choose the shared branch independently of the input and frame samples with probability alpha. For positive and negative input, the probabilities of a positive sign are respectively (1 + alpha)/2 and (1 - alpha)/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-marker-joint-variation"),
                DeclarationHandle.Create(Module + "full_joint_total_variation"),
                H("Exact total variation of full records"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For alpha between zero and one, the absolute probability difference is at most alpha for every event in the full marker and path record. The positive Frobenius score event attains alpha."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-marker-equal-prior"),
                DeclarationHandle.Create(Module + "equal_prior_optimum"),
                H("The optimal equal-prior decision"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With equal priors, a positive score attains success probability (1 + alpha)/2. No other event decision on one full record has larger success probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-marker-reconstruction"),
                DeclarationHandle.Create(Module + "three_markers_recover"),
                H("Three signed cyclic markers recover the missing entries"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Keep the real response fixed across settings. The three settings can use independently drawn frames. Within each setting, apply its common sampled frame to the cyclic marker and the response. Twice the skew part of the ordinary measured mean gives the skew component of the response. Subtract the marker contribution of that component. The corrected scalar rows are (1,1,1), (-1,1,-1), and (-1,-1,1). For corrected values a, b, c, the symmetric off-diagonal entries are -(b+c)/2, (a+b)/2, and (a+c)/2. Any family of fewer than three linear readings of the three entries has a nonzero kernel, since an injective linear map would require a target of dimension at least three."))),
                DescribeRole.Theorem),
            Paragraph(Text("The source proof is the shared-marker result accompanying formalization request 1619, recorded in request 1616 comment 7437397853.")))));
}

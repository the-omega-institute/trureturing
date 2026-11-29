using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AlphaGeometry;

internal sealed class HermitianFourthRootShapeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The pullback metric and outward shape of the fourth-root density immersion.",
        H("Hermitian fourth-root shape"),
        Blocks(
            Paragraph(Text(
                "The pullback metric is the Gram matrix for the real Hilbert–Schmidt pairing of "
                + "the derivatives of the scaled immersion. At a chart point put Y = ρ^(1/4), "
                + "d = √Tr(Y⁶), and u = Y³/d. Let P be the orthogonal projection away from u and "
                + "let K be the differential of cubing at Y. The outward normal derivative along "
                + "the scaled immersion is induced by PKP/(4d). The entry of the second fundamental "
                + "form defined by pairing the normal with the derivative of a frame vector has the opposite sign.")),
            Node("metric4", "Fourth-root pullback metric",
                "The metric uses the derivatives of the actual matrix-valued CFC immersion.",
                DescribeRole.Definition),
            Node("shape4", "Ambient shape operator",
                "The compressed cube derivative PKP scaled by 1/(4d).", DescribeRole.Definition),
            Node("secondForm4", "Second fundamental form",
                "The pairing of the normal with the derivative of a tangent frame vector.",
                DescribeRole.Definition),
            Node("immersion4_shape_derivative", "Outward normal differential",
                "When n > 0, the derivative of the outward normal at a positive definite chart point is the ambient shape operator applied to the differential of the scaled immersion."),
            Node("secondForm4_eq_shape", "Second form from the ambient shape",
                "When n > 0 at a positive definite chart point, each second form entry is minus the pairing of its first frame vector with the ambient shape applied to its second frame vector."),
            Node("scalarCurvature_metric4_eq_shape", "Scalar curvature from the ambient shape",
                "When n > 0 at a positive definite chart point, the scalar curvature of the actual pullback metric equals the squared real trace of the ambient shape minus the real trace of its square."),
            Node("scalarCurvature_metric4_eq_quartic_ratio", "Fourth-root scalar curvature in power sums",
                "At a positive definite trace-one chart point in dimension n > 0, let pᵢ be the density eigenvalues and sⱼ = ∑ᵢ (pᵢ^(1/4))ʲ. "
                + "For T = 2ns₂ + s₁² and U = 2ns₄ + 4s₁s₃ + 3s₂², the scalar curvature is ((T² − U)s₆ − 6Ts₈ + 18s₁₀)/(16s₆²). "
                + "The real Hermitian readout in an eigenbasis has one coordinate for each diagonal entry and two for each unordered off-diagonal pair, with cubic derivative coefficient yᵢ² + yᵢyⱼ + yⱼ² on both off-diagonal coordinates. "
                + "The eigenvalues yᵢ of the chart root have the same power sums as pᵢ^(1/4). The normal contractions are 3s₈/s₆ and 9s₁₀/s₆, and the rank-one trace contraction yields the ratio. The same argument covers repeated eigenvalues."),
            Paragraph(Text(
                "For Gibilisco and Isola’s p = 4 case, let A and B be positive definite complex density matrices "
                + "of trace one in the same dimension n ≥ 2. Let a and b be their Hermitian eigenvalue vectors. "
                + "The chart recovers each density matrix from its coordinates, so the chart metric at each "
                + "state is the pullback of the real trace pairing under the embedding ρ ↦ 4ρ^(1/4). "
                + "Positive definiteness makes the eigenvalues positive, and the trace condition makes their sum one. "
                + "The curvature identity above therefore evaluates the two curvatures at the spectral ratios of a and b.")),
            Paragraph(Text(
                "If a is more mixed than b, the decreasingly sorted prefix sums of a are bounded above by those "
                + "of b and the totals agree. The positive transfer chain starts at b and ends at a. "
                + "Each positive transfer is a T-transform, so the chain comparison gives scalar curvature at B "
                + "less than or equal to scalar curvature at A. Equality holds exactly when a is a permutation of b, "
                + "and the inequality is strict otherwise. Equal eigenvalue multisets also satisfy the prefix "
                + "comparison, since their sorted vectors agree. This includes repeated eigenvalues. The chain and its comparison are given by "),
                Ref("D5/S3/Geometry/AlphaGeometry/LogScalarCurvatureMonotone.moreMixed_positive_chain"),
                Text(" and "),
                Ref("D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio_chain"),
                Text("."))),
        []));

    private static DocumentBlock Node(
        string name, string title, string prose, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("hermitian-fourth-root-shape-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}

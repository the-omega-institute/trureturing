using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction;

internal sealed class UniversalLpHullAndProjectionGapDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hull centers of finite predecessor clouds control the residuals of skew gains on a chordal graph.",
        H("Hull radii and the projection gap"),
        Blocks(
            Describe.Lean(DescribeId.Create("hull-reconstruction"),
                DeclarationHandle.Create(Root + "UniversalLpHullAndProjectionGap.chordal_reconstruction_le_four_mul_hull_radius"),
                H("Reconstruction from hull centers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a vertical edge the two predecessor clouds share a matched site after translation by the edge gain. On a horizontal edge the smaller predecessor set supplies convex weights that can be transferred to the larger cloud. With cloud radii at most twice the given radius, the resulting edge cap is four times that radius."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lp-hull-radius"),
                DeclarationHandle.Create(Root + "LpHullGap/BasicRadius.exists_lp_hull_center_le_two"),
                H("The powered hull-radius bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The dimension controls the size of the reduced cloud. The weighted pair estimate then bounds the powered radius of a center in the original convex hull."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lp-reconstruction"),
                DeclarationHandle.Create(Root + "UniversalLpHullAndProjectionGap.lp_chordal_reconstruction_le"),
                H("The dimension-dependent chordal cap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Convex separation reduces the hull-radius estimate to a bound for weighted pair costs on at most one more site than the dimension. For powers between one and two, the coordinate bound gives a reconstruction cap for every finite chordal graph."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("subquadratic-reconstruction"),
                DeclarationHandle.Create(Root + "UniversalLpHullAndProjectionGap.lp_chordal_reconstruction_strict_lt_two"),
                H("Strict improvement below exponent two"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For powers strictly between one and two, a scalar deficit controls the error from rounding centered coordinates to two magnitudes. Appending a constant column produces a square sign matrix. In orders at least six that are not divisible by four, the squared correlations force a Gram error exceeding the rounding allowance."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("superquadratic-radius"),
                DeclarationHandle.Create(Root + "LpHullGap/SuperquadraticRadius.lp_hull_radius_saving_gt_two"),
                H("A hull-radius saving above exponent two"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cosine integral and the least site weight sharpen the powered pair-cost estimate. Optimizing the resulting rational function gives the hull-radius coefficient. The saving is strict for positive diameter."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("subquadratic-radius"),
                DeclarationHandle.Create(Root + "LpHullGap/SubquadraticCloud.lp_hull_radius_saving_lt_two"),
                H("A quantitative hull-radius saving"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The parity obstruction on the augmented sign matrix forces a positive deficit in the powered circumradius. The saving is proportional to the product of the distances from the two endpoint exponents, divided by 280 times the square of the number of padded sites."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ell-one-projection"),
                DeclarationHandle.Create(Root + "LpHullGap/L1Projection.l1_absProjConst_eq"),
                H("The exact ell-one projection constant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite sign embedding is an isometry. The uniform signed synthesis is a left inverse by the sign covariance identity. Its upper bound agrees with the trace lower bound, and the common value is the central-binomial expression for the first absolute sign moment."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sign-fourth-moment"),
                DeclarationHandle.Create(Root + "LpHullGap/SignMean.signMean_fourth_moment_lower"),
                H("An absolute sign moment from the second and fourth moments"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Averaging over one sign at a time gives the exact second and fourth moments. Cauchy–Schwarz bounds the fourth moment in terms of the second and then bounds the first absolute moment from below."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("projection-gap"),
                DeclarationHandle.Create(Root + "UniversalLpHullAndProjectionGap.lp_chordal_strictly_below_absProjConst"),
                H("Reconstruction below the absolute projection constant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The absolute projection constant is evaluated in the space of bounded functions on the dual unit ball. Coordinatewise Hahn–Banach transfers every projection on this superspace to any other isometric superspace with a weakly smaller norm.")),
                    Paragraph(Text("The trace of a left inverse gives a lower bound from finite sign evaluations. Their absolute first moment is bounded below by the all-ones sign mean and by the fourth-moment inequality. Interpolation gives a strict comparison with the chordal cap in every dimension at least 23, including both endpoint exponents."))),
                DescribeRole.Theorem))));
}

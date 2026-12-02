using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction;

internal sealed class BanachFiniteHeightStrictSubFourDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rooted clique-tree height controls the reconstruction of skew gains in real Banach spaces.",
        H("The strict finite-height Banach gap"),
        Blocks(
            Result("three-halves", "banach_finite_height_le_sub_four_three_halves",
                "The three-halves bound",
                "For a finite chordal graph with a rooted clique tree of height at most h, a skew gain with unit triangle curl admits a real normed-space potential whose residual cap is four minus the reciprocal of four times (three halves) to the h minus three.",
                "Root each connected component at a vertex of minimum birth depth. Induction on breadth-first layers puts every predecessor outside layer zero in a strictly earlier birth bag. On the ancestor path of the current bag, candidate cohorts in successive layers form disjoint sets whose total size is at most h.",
                "Each nonempty predecessor-cohort path contributes once to a counter. If the candidate counts are n₁, n₂, and so on, the counter is bounded by the sum of their initial products. The recurrence gives twice ((three halves) to the h minus one)."),
            Result("cube-root-three", "banach_finite_height_le_sub_four_cube_root_three",
                "The cube-root-three bound",
                "A second bound for every such gain is four minus the reciprocal of six times three to the h over three minus five. The same count works with the cube root of three and prefactor three."),
            Result("strict-four", "banach_finite_height_strict_lt_four", "The joint strict cap",
                "The larger reciprocal gap gives one potential with the smaller residual cap. Both denominators are at least one.",
                "The shadow clique and its common predecessor give two-edge sites of diameter at most two. Averaging gives horizontal cap three, and matching the sites of a common birth cohort gives cap one there.",
                "Give a cohort represented by p mass proportional to one plus the path counter at p. Interpolate the original potential toward the average of neighboring potentials transported across the predecessor edges. On a vertical edge, the weight of the earlier endpoint's cohort pays for that endpoint's shift and leaves the uniform reciprocal improvement. Horizontal edges stay inside the cap by the total shift bound."),
            Result("coefficient", "banach_finite_height_coefficient_le", "The universal coefficient",
                "The supremum of strict finite obstruction thresholds satisfies the same joint bound. Every individual threshold is bounded by applying the potential theorem to the gain that witnesses it."),
            Result("periodic-witness", "banach_finite_height_periodic_band_ge_dwt",
                "Finite witnesses for the weighted periodic trace",
                "For positive integers w and q with w(q+1) at most h, every strict threshold below the weighted trace ratio has a finite Banach witness. The numerator is (4w−2)q+3w−1 and the denominator is w(q+1)+1−1/w.",
                "In each nonzero residue the first jump has mass 1/w. Gauge its signed order cochain by the terminal age so the smaller triangle budget also fits the edge budget of the finite realization. Full and final jumps retain mass one. The residue contributions telescope and the total cochain sum is zero at both common endpoints.",
                "Use the rolling clique histories and their finite chain realization. Their prefix tree has rooted height at most w(q+1). Refine the finite history parameters until the localization error lies inside the prescribed strict margin."),
            Result("periodic-ratio", "weighted_periodic_band_ratio_le_banach_coefficient",
                "The periodic ratios bound the coefficient",
                "Strict witnesses for every smaller threshold imply the closed lower bound on the supremum."),
            Result("floor-gap", "banach_finite_height_gap_le_two_sqrt_two", "An explicit height-dependent gap",
                "For h at least eight, set w to the floor of the square root of 2h and q to the floor of h/w minus one. The gap from four is at most 2/w+(w+5)/(h−w+1)."),
            Result("asymptotic", "banach_finite_height_gap_eventually_lt", "The normalized asymptotic estimate",
                "For every positive tolerance, the normalized gap is eventually below twice the square root of two plus that tolerance. The arithmetic–geometric mean inequality gives the matching coefficient within the weighted periodic family."),
            Result("periodic-sharpness", "weighted_periodic_band_asymptotic_sharp",
                "Sharpness for the periodic family",
                "Every admissible pair has an asymptotic normalized gap at least twice the square root of two. At every sufficiently large height the floor choice has a normalized gap within any positive tolerance of that value."),
            Result("single-cohort", "banach_single_cohort_retention_le_two", "The one-cohort cap",
                "If each birth separator lies in a single earlier birth cohort, a common pivot in that separator gives within-cohort cap one by a triangle. The earlier cohort residual plus one triangle gives cap two on every entering edge, at arbitrary height."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string heading,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(paragraphs.Select(text => Paragraph(Text(text))).ToArray()), DescribeRole.Theorem);
}

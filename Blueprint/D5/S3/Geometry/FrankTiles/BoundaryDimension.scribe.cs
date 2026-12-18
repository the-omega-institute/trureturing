using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class BoundaryDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/BoundaryDimension";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact real tile boundary dimension, strictness, limit, and component attainment.",
        H("Exact Euclidean boundary dimension and Frank et al. Conjecture 1.2"),
        Blocks(
            Paragraph(
                Text("For natural k write M=3k+1 and let K_k be the real base-three tile of the digits {-1,0,M}. Let O_s be K_k intersected with K_k+s and rho_k the spectral radius of the folded core with heights 1 through floor(M/2). The exact definitions are "),
                Ref("D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile"),
                Text(", "),
                Ref("D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap"),
                Text(", and "),
                Ref("D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius"),
                Text(".")),
            Describe.Lean(
                DescribeId.Create("exists-overlap-dim-h-ge-contact-radius"),
                DeclarationHandle.Create(Module + ".exists_overlap_dimH_ge_contactRadius"),
                H("An actual overlap gives the spectral lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every positive k, some signed core displacement s has Hausdorff dimension at least log(rho_k)/log(3). The nonnegative folded spectral weight lifts to a signed weight, giving a labelled path law starting at a positive state. Its exponential cylinder bound and the uniform Euclidean multiplicity estimate give the lower bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dim-h-overlap-le-contact-radius"),
                DeclarationHandle.Create(Module + ".dimH_overlap_le_contactRadius"),
                H("The spectral upper bound on every nonzero overlap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For k>0 and any nonzero integer s, dimH O_s ≤ log(rho_k)/log(3). For a core state the exact depth-n forward label counts are bounded by row sums of the nth folded matrix power. For any d > log(rho_k)/log(3), choose rho_k < q < 3^d. Gelfand’s formula bounds the counts by q^n eventually. The cylinder diameter is diam K_k·3^(-n), so the d-dimensional cover sums tend to zero.")),
                    Paragraph(Text("If a terminal state lies outside the signed core, its nonzero overlap is empty or a singleton. The resulting finite-word images form a countable exceptional set of dimension zero. The countable exception and core covers give the stated bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dim-h-frontier-zero"),
                DeclarationHandle.Create(Module + ".dimH_frontier_zero"),
                H("Order zero has zero boundary dimension"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At k=0 the digit set is {-1,0,1}. The core is empty and the nonzero overlaps consist only of singleton endpoints. The exact frontier decomposition gives dimension zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("contact-radius-zero"),
                DeclarationHandle.Create(Module + ".contactRadius_zero"),
                H("Order-zero radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The folded core matrix has empty index type at k=0 and contactRadius(0)=0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dim-h-frontier-eq-contact-radius-all"),
                DeclarationHandle.Create(Module + ".dimH_frontier_eq_contactRadius_all"),
                H("Exact logarithmic dimension identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural k, dimH(frontier(tile k)) equals ENNReal.ofReal(log(contactRadius(k))/log(3)). For k>0 the radius is at least two, so this is the ordinary nonnegative real expression log(rho_k)/log(3).")),
                    Paragraph(Text("The finite frontier union of actual integer overlaps and the Euclidean spectral upper and lower bounds give equality. The k=0 case combines the zero-radius and zero-dimension theorems with Lean’s totalized Real.log(0)=0. The positive-order identity is the contact-dimension formula for this source family, established here by the real cylinder covers and mass estimate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dim-h-frontier-lt-one"),
                DeclarationHandle.Create(Module + ".dimH_frontier_lt_one"),
                H("Every finite order has boundary dimension below one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural k the real frontier dimension is strictly less than one. At positive k the radius is strictly less than three, is at least two, and the exact logarithmic identity gives the strict inequality. At zero the dimension is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dim-h-frontier-tendsto-one"),
                DeclarationHandle.Create(Module + ".dimH_frontier_tendsto_one"),
                H("Conjecture 1.2 for both parities"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For the actual tile with digit set {-1,0,3k+1}, the function k ↦ dimH(frontier(tile k)) tends to one on the natural-number atTop filter. This specializes to all positive orders of Conjecture 1.2. The dimension is Mathlib’s Hausdorff dimension for the usual real metric.")),
                    Paragraph(Text("Uniform reverse survival gives rho_k ≥ 3·(2/3)^(1/T) for T=floor(log_3(3k+1)) at every positive k. Since T tends to infinity and rho_k≤3, the radius tends to three. The Euclidean lower dimension bound tends to one by continuity of log at three, while dimH of the real line is one. Equivalently, the exact formula yields a lower bound of 1-log(3/2)/(T log 3) and the strict pointwise upper bound. Both parities are included without a monotonicity assumption.")),
                    Paragraph(Text("The family, contact-graph framework, spectral dimension formula and conjecture are attributed to the cited source and its references. The uniform word estimate and direct Euclidean mass proof settle this precise statement in Lean. The cited source itself points to Keesling [12, Section 2]. Exact coverage of this family in the unavailable full examples section and worldwide priority remain unverified."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("frank-2026-digit-tile-boundary-dimension-limit"),
                    ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("signed-component-states"),
                DeclarationHandle.Create(Module + ".signedComponentStates"),
                H("Integer states of a strongly connected signed block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take the integer values of all signed-core vertices in the strongly connected component of the specified vertex of signedContactMatrix(k)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exists-maximal-signed-component-probability"),
                DeclarationHandle.Create(Module + ".exists_maximal_signedComponent_probability"),
                H("A maximal-component probability"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For k>0 there exist a signed component of radius rho_k, an initial displacement s inside its state set, and a probability μ on actual signed paths there with every labelled length-n cylinder of mass at most C·rho_k^(-n) for some finite nonnegative C. The positive Perron vector on the maximal component, extended by zero outside it, provides the row weight for the path measure."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-maximal-signed-component-overlap-dim-h-eq"),
                DeclarationHandle.Create(Module + ".exists_maximal_signedComponent_overlap_dimH_eq"),
                H("A signed overlap attains the full dimension"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every positive k, a signed component with spectral radius rho_k contains a signed displacement s for which dimH O_s = ENNReal.ofReal(log(rho_k)/log(3)). Apply the maximal-component probability and Euclidean mass estimate for the lower bound and the overlap cover estimate for the upper bound."))),
                DescribeRole.Theorem))));
}

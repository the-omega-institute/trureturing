using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks;

internal sealed class Q61QuadraticReturnBoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound";
    private const string Digest =
        "Quadratic upper bounds for offline min-plus payoffs with marked returns.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Algebra.BigOperators.Fin"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.SpecificLimits.Basic"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Data.List.OfFn")),
        H("Quadratic bounds for the return reward"),
        Blocks(
            Paragraph(Text("In the three-state complete-Bob game, Alice fixes a legal walk. "
                + "Bob's raw scores start at zero and update on an edge f by F_f(x)ⱼ = minᵢ(xᵢ + M_f(i,j)). "
                + "Both Bob endpoints are free, so the physical payoff is the least final score. "
                + "A reward e adds e to all nine entries of each marked matrix, increasing the payoff by e for each marked occurrence. "
                + "The loss of an unperturbed step or word is the drop in the mean μ of the three raw scores.")),
            Describe.Lean(
                DescribeId.Create("wrapped-return-matrix-reset"),
                DeclarationHandle.Create(Module + ".wrappedReturnMatrix_starReset"),
                H("The four marked matrices reset at their singleton guards"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The four wrapped C → P branches have guards z = (z₁,z₂), with z₁ and z₂ independently equal to 2 or 3 according to their Boolean cuts. "
                        + "Put U = (−s,z₁−s,z₂−s) with s = (z₁+z₂)/3. The unperturbed matrix entry is −Uⱼ plus a residual, whose three rows are (0,z₁,z₂), (−z₁,0,1), and (−z₂,1,0).")),
                    Paragraph(Text("For every choice of the two cuts, the matrix satisfies the reset conditions at U. "
                        + "The mean of U is zero, the diagonal candidates and those in row or column zero all tie at zero, and every candidate is nonnegative. The update at U therefore gives raw zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("preceding-mark-loss-controls-block"),
                DeclarationHandle.Create(Module + ".block_gap_le_loss_add_twice_markLoss"),
                H("The loss on a preceding mark controls the next block's deviation from zero start"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Suppose a matrix A satisfies the reset conditions at a mean-zero guard U. For any raw input x let ℓ = μ(x) − μ(F_A(x)). "
                        + "The diagonal deficits are nonnegative and sum to 3ℓ. The tied comparisons through row and column zero bound the spread of x − U by that sum, and every output coordinate lies between the minimum and maximum of x − U. "
                        + "The spread of the output is thus at most 3ℓ, and centering its three coordinates at their mean gives sup norm at most 2ℓ.")),
                    Paragraph(Text("For any following word of three-state matrices, any lower bound g on its loss from raw zero is also a lower bound on its loss from F_A(x) plus 2ℓ. "
                        + "A common score shift preserves a word's loss, and the same matrix word is nonexpansive in sup norm, so the comparison uses the centered output of the actual preceding step."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("disjoint-inter-mark-loss"),
                DeclarationHandle.Create(Module + ".interMark_reciprocal_sum"),
                H("Disjoint inter-mark blocks charge the physical loss"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume every edge has nonpositive diagonal sum, all marks land at P, and each marked matrix satisfies the reset conditions at some guard. "
                        + "Assume that every legal walk from P containing a mark loses at least c/n from raw zero, where n is its length.")),
                    Paragraph(Text("For any legal walk from any vertex and raw input, let r be its mark count and L its loss. "
                        + "Take the disjoint blocks that begin immediately after a mark and end with the next mark. Their positive lengths nᵢ sum to at most the walk length, and their number is max(r−1,0). "
                        + "For each block, c/nᵢ is bounded by its actual loss plus twice the preceding mark's loss. "
                        + "The block losses sum to at most L, and the preceding marks are distinct and also have total loss at most L, since all step losses are nonnegative. Thus the sum of c/nᵢ is at most 3L."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quadratic-loss-in-mark-count"),
                DeclarationHandle.Create(Module + ".wordLoss_ge_quadratic"),
                H("The loss grows quadratically in the number of marks after the first"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under the inter-mark hypotheses with c ≥ 0, any walk of length at most T has loss at least (c/3) max(r−1,0)²/T from any raw input, where r counts the marked occurrences. "
                        + "Cauchy–Schwarz bounds the sum of the reciprocal block lengths using their total length. When T is zero, the lower bound is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("inverse-length-gap-from-quadratic-entries"),
                DeclarationHandle.Create(Module + ".zeroStart_gap_of_quadraticEntries"),
                H("Quadratic-integer separation gives an inverse-length loss gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take d > 0 and C > 0. Suppose every matrix entry, multiplied by d, lies in ℤ[√2] and has absolute conjugate at most dC after scaling. "
                        + "For any word of positive length n starting at raw zero, each terminal score is an attained sum of n entries. "
                        + "The endpoint mean μ therefore satisfies 3dμ ∈ ℤ[√2] with absolute conjugate at most 3dCn. "
                        + "If μ < 0, the absolute norm of 3dμ is a positive integer, so the loss from raw zero is at least 1/((3d)²Cn)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("strict-loss-from-excluding-tightness"),
                DeclarationHandle.Create(Module + ".endpointMean_neg_of_not_tight"),
                H("Excluding a tight zero-start execution makes the final mean negative"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Suppose every edge has nonpositive diagonal sum. For any legal walk from any vertex, if the walk from raw zero fails tightness for the identity assignment with zero edge caps and zero vertex potential, its final mean is strictly negative. "
                        + "Here tightness requires each diagonal sum to be zero and each diagonal candidate to attain its column minimum at the physical prefix scores."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rewarded-walk-upper-bound"),
                DeclarationHandle.Create(Module + ".matrixMinimum_reward_le"),
                H("An inverse-length gap bounds the rewarded physical payoff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under the inter-mark hypotheses with c > 0, for e ≥ 0 the rewarded physical payoff of any legal walk of length at most T is at most e + e²T/(4(c/3)). "
                        + "The least final score is bounded by the mean. Starting at raw zero, the rewarded mean is er − L. Completing the square in r after applying the quadratic loss bound yields the estimate, including walks with no marks."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("wrapped-return-finite-horizon-upper-bound"),
                DeclarationHandle.Create(Module + ".matrixMinimum_wrappedReturn_reward_le"),
                H("The wrapped returns give an explicit finite-horizon coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let d,C > 0 and e ≥ 0. Suppose all edge matrices have nonpositive diagonal sum and every entry scaled by d lies in ℤ[√2] with absolute conjugate at most dC. "
                        + "Every marked edge must land at P and have one of the four wrapped matrices. Assume the unperturbed final mean from raw zero is strictly negative for every legal walk from P containing a mark.")),
                    Paragraph(Text("Any legal walk from any start with length at most T then has physical payoff at most e + (3(3d)²C/4)e²T when e is added entrywise on marks. "
                        + "This uses the original rewarded matrices with both Bob endpoints free."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quadratic-upper-bound-at-the-value-limit"),
                DeclarationHandle.Create(Module + ".value_le_of_finite_upper"),
                H("The finite-horizon bound passes to the value limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If a real sequence best(T) satisfies best(T) ≤ e + KT for every positive integer T and best(T)/T converges to V, then V ≤ K. "
                        + "In particular, an existing limit of the normalized rewarded maxima satisfies V(e) ≤ (3(3d)²C/4)e² under the wrapped-return hypotheses, by taking maxima over walks with either Alice start rule."))),
                DescribeRole.Theorem),
            Paragraph(Text("For the unscaled compiler, the ordinary upper-bound argument takes d = 3 and C = 96. "
                + "A tight walk from P and raw zero through its first mark would have to avoid the lossy connectors and simulate the zero-counter run through Halt. "
                + "Nonhalting therefore supplies the strict zero-start loss for every walk from P containing a mark.")),
            new DocumentBlock.Section(H("Ordinary Theorem 12.1 in §12. Matching quadratic bounds"), Blocks(
                Paragraph(Text("Use the unscaled three-state compiler with reward e on all four guarded C → P returns. "
                    + "Suppose the deterministic run from two zero counters never halts, but the instruction graph has a directed path from the initial instruction q₀ to Halt. "
                    + "The instruction graph includes every instruction outcome regardless of the counter test. "
                    + "Choose any such path of h arrows and one compiled transfer row per arrow, with left-loop strides b₁ through bₕ. "
                    + "Set R_b = (3+3b)/2, m = 2h+1, S equal to the sum of R_{bᵢ} over the chosen rows plus (h+1)R₁, and Λ = 3h+6+2mS.")),
                Paragraph(Text("With D = 9 and C_* = 96, for every real 0 < e ≤ 1 the original rewarded value satisfies "
                    + "e²/(2Λ) ≤ V(e) ≤ (3D²C_*/4)e² = 5832e². Thus V(e) = Θ(e²) as e decreases to zero. "
                    + "Both bounds hold with free Alice endpoints or with Alice required to start at P. "
                    + "The upper bound is uniform over all nonhalting instances of the unscaled compiler, including those with Halt unreachable in the instruction graph.")))))));
}

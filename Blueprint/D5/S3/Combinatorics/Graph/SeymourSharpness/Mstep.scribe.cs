using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SeymourSharpness;

internal sealed class SeymourSharpnessMstepDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SeymourSharpness/Mstep.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A corrected rooted radius for balanced dependent successor-window compositions.",
        H("Minimum-root radius in successor-window compositions"),
        Blocks(
            Paragraph(Text("The index carrier I and the dependent carriers C_i have independent universes. "
                + "Neither I nor the total Sigma carrier is required to be finite. For a natural m, "
                + "the actual composition relation has every cross edge to each of the first m "
                + "successor fibers and every edge of the internal relation A_i. The internal clause "
                + "uses equality transport in C. All degrees, global minimum comparisons, exact "
                + "second neighborhoods, endpoint predicates and walks refer to this one composition.")),
            Paragraph(Text("The graph definitions and generic dependent-composition decomposition are "
                + "the existing SeymourSharpness definitions. ExactSecond excludes the root and its "
                + "direct outneighbors and requires two actual edges. Good compares the actual first "
                + "and exact second cardinalities. Walk permits length zero. The results below are "
                + "internal structural estimates related to Sadhukhan and Sen, arXiv:2606.30588v2, "
                + "Conjecture 1.6. That paper is not asserted to contain these estimates. The "
                + "unrestricted every-minimum-root radius conjecture remains unresolved; finite "
                + "global Seymour existence and directed-cycle-power kernel results do not supply "
                + "this rooted quantitative conclusion. No literature originality claim is made.")),
            Node("iterate-window", "A finite successor window", "iterateWindow",
                "For every type I, successor sigma:I->I, natural l and m, and i,j:I, "
                + "iterateWindow(sigma,l,m,i,j) means that there exists a natural t with l<t, "
                + "t<=l+m and j=sigma^t(i). In particular l=0 gives exactly the first m positive "
                + "iterates, and l=m gives the next m iterates. This definition has no finiteness "
                + "or no-return assumption and is empty when m=0.", DescribeRole.Definition),
            Node("window-size", "The dependent fiber-size sum", "windowSize",
                "For every I:Type u, C:I->Type v, successor sigma, natural l,m and i:I, "
                + "windowSize(sigma,C,l,m,i) is the sum, over s:Fin m, of Nat.card of "
                + "C_(sigma^(l+s.val+1)(i)). This is a finite sum for arbitrary I. Its definition "
                + "does not assume that the fibers are finite or nonempty. In the cardinality "
                + "theorems those assumptions and the required orbit distinctness are explicit.",
                DescribeRole.Definition),
            Node("mstep-asymm", "Orientation of the first window", "mstep_asymm",
                "For every I, sigma and natural m, assume at every index i that sigma^t(i)!=i "
                + "for every natural t with 1<=t<=2m. Then iterateWindow(sigma,0,m) is asymmetric: "
                + "for all i,j, its edge i->j excludes its reverse j->i. This helper also permits "
                + "m=0. Two purported reverse edges would give a return of positive length at "
                + "most 2m. The helper is consumed by the exact second-window decomposition.",
                DescribeRole.Theorem),
            Node("mstep-degrees", "Actual first and exact second degree formulas", "mstep_degrees",
                "For independent universes u,v, every I:Type u and C:I->Type v with all C_i "
                + "finite, every sigma, every natural m>=1, every internal relation family A, "
                + "and every root i,a, assume no return through 2m at every index and nonempty "
                + "C_i at every index. The actual first degree at (i,a) equals outDegree(A_i,a) "
                + "plus windowSize(sigma,C,0,m,i). Its exact second degree equals "
                + "secondDegree(A_i,a) plus windowSize(sigma,C,m,m,i). Internal asymmetry and "
                + "balance are not hypotheses of these two formulas. No return at every index "
                + "makes orbit positions zero through 2m pairwise distinct without global "
                + "injectivity. A dependent bijection counts each finite cross window, and the "
                + "existing composition_exact_second separates internal and base second neighbors.",
                DescribeRole.Theorem),
            Node("mstep-bad-window-barrier", "Failure through T forces the degree barrier",
                "mstep_bad_window_barrier",
                "Use the complete degree-formula scope, and assume each A_i is asymmetric and "
                + "pointwise balanced: its first degree equals its exact second degree at every "
                + "internal vertex. For every root (i,a), natural T, and global minimum comparison "
                + "of its actual outdegree delta against every vertex, assume that every endpoint "
                + "of every actual root walk of length k<=T fails Good. Then "
                + "3*(T+outDegree(A_i,a))+m+2<=delta. To prove this, put tau=sigma^m and let S_j "
                + "be the first-window fiber sum at tau^j(i). The existing functional walk lift "
                + "for tau, followed by the existing edge-preserving walk map, realizes actual "
                + "walks of the same length in the first-m composition. Bad endpoints give "
                + "S_(j+1)<S_j for j<=T. Induction gives S_j+j<=S_0 for j<=T+1. The last fiber "
                + "of S_T is tau^(T+1)(i); its internal degree e satisfies 2e+m<=S_T, by the "
                + "existing neighborhood capacity and nonemptiness of the other m-1 fibers. "
                + "Actual global minimality gives delta<=e+S_(T+1), while delta=d_0+S_0. "
                + "Combining these inequalities proves the barrier. All natural subtractions "
                + "in the supporting estimates retain their truncated meaning.", DescribeRole.Theorem),
            Node("mstep-minimum-root-bound", "A Seymour endpoint within the corrected radius",
                "mstep_minimum_root_bound",
                "For independent universes u,v, every arbitrary I:Type u, every dependent "
                + "C:I->Type v whose fibers are finite and nonempty, every natural m>=1, every "
                + "successor sigma with no return through 2m at every index, and every asymmetric "
                + "pointwise balanced internal relation family A, let R be the actual first-m "
                + "composition. For every i:I and a:C_i whose actual outdegree is globally "
                + "minimum, there exist a natural k and actual vertex w with "
                + "k<=((outDegree(R,(i,a))-(m-1))/3)-outDegree(A_i,a), an actual R-walk of "
                + "length k from (i,a) to w, and Good_R(w). Division is natural floor division; "
                + "both subtractions truncate at zero. The proof substitutes this same natural "
                + "radius for T in the failure barrier and obtains an arithmetic contradiction, "
                + "including the truncation cases. Zero walks, cycles longer than 2m, unequal "
                + "fibers, noninjective and nonsurjective sigma, infinite I and infinite total "
                + "carrier remain in scope. There is no finite-index, equal-size, kernel-vector, "
                + "degree, order, m or path cutoff hypothesis. The existing Family theorem "
                + "consumes this general proof at m=1, and its lower walk bound forces length r.",
                DescribeRole.Theorem)), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

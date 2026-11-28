using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SeymourSharpness;

internal sealed class SeymourSharpnessFamilyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SeymourSharpness/Family.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/sadhukhan2026locating");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Seymour-distance sharpness for every parameter", H("Exact Seymour-distance sharpness for every parameter"),
        Blocks(
            Paragraph(Text("Theorem 1.2 of the cited paper gives the sharpness construction developed in its Section 3. The stated theorem gives the lower distance bound; its block V_r supplies exact attainment. The reusable SeymourSharpness library supplies the dependent composition, modular circulants, block construction and neighborhood calculations. The two sharpness conclusions combine its minimum-root characterization and walk lower bound with a rooted bound for balanced functional compositions, then reindex the actual relation to Fin n. The finite sharpness construction is from the cited paper. The functional-composition estimate below concerns a structured class and does not prove the proposed universal upper bound for arbitrary oriented graphs.")),
            Paragraph(Text("The library theorem functional_minimum_root_bound allows independent universes for an arbitrary index type I and its dependent carriers C_i. Every carrier is finite and nonempty. The successor function sigma has no fixed points or two-cycles; the Lean condition sigma(sigma(i)) != i already excludes both. Each internal relation A_i is asymmetric, and at every internal vertex its outdegree equals its exact second degree. On the one actual Sigma composition, edges go either to every vertex of C_(sigma(i)) or to an internal neighbor in C_i, with equality transport. For every globally minimum-outdegree root (i,a), of actual outdegree delta and internal outdegree d_0, the theorem gives a natural k and a Seymour endpoint w with an actual directed walk of length k and k <= delta/3-d_0. Division is floor division and subtraction truncates at zero. Neither I nor the total Sigma carrier must be finite, and sigma need not be injective or surjective.")),
            Paragraph(Text("For the estimate, let n_j be the size of the fiber at the j-th successor of the root index. The internal first and exact second neighborhoods are disjoint and both exclude the root, so pointwise balance gives 2d_j+1 <= n_j. The composition formulas give actual first and exact second degrees d_j+n_(j+1) and d_j+n_(j+2). Thus a bad endpoint forces n_(j+2) < n_(j+1). Complete cross edges lift every finite successor trajectory to an actual walk. If every reachable endpoint through time t is bad, induction gives n_(j+1)+j <= n_1 for j <= t+1. Global minimality at a vertex of fiber t+1 gives delta <= d_(t+1)+n_(t+2). These inequalities, together with delta=d_0+n_1, imply 3(t+1+d_0) <= delta. Taking t=delta/3-d_0 contradicts floor division, including the case where subtraction truncates.")),
            Node("family-sharpness", "Every minimum root has exact distance r", "family_sharpness",
                "Exactly the q vertices of block zero have minimum outdegree delta=3r+2. For 1<=i<=r, the degree is the integer part of (delta-i)/2 plus delta-i, which exceeds delta. The final two blocks have degrees r+2delta+1 and delta+q. Blocks before r have exact second degree one less than first degree, while block r is Seymour. Each arc stays in its block or advances one block, so projection bounds all walks to Seymour endpoints below by r. To apply functional_minimum_root_bound, take I=ZMod(r+3), C_i=ZMod(blockSize(q,r,i)), sigma(i)=i+1, and A_i=internal(q,r,i). The cycle is asymmetric, each fiber is nonempty for q positive, and internal_degrees supplies pointwise balance at every vertex. The characterization minimum_iff gives global minimality of each root under consideration, and its internal degree is zero. The general estimate therefore gives a walk to a Seymour endpoint of length at most (3r+2)/3=r. The existing lower bound forces that very walk to have length exactly r. All statements include r=0."),
            Node("exists-sharpness", "The finite-carrier existence theorem", "exists_sharpness",
                "For every positive q and every natural r, there exist n and one asymmetric relation on Fin n whose minimum outdegree is 3r+2, which has exactly q minimum roots, and in which every minimum root has a length-r walk to a Seymour endpoint and every walk to every Seymour endpoint has length at least r. The finite reindexing transports the relation, both neighborhood cardinalities, and directed walks. The selected positive-r statement follows directly. The proof also covers r=0 without an additional hypothesis.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}

using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1221Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1221";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cayley words avoiding 1221",
        H("Cayley words avoiding 1221"),
        Blocks(
            Paragraph(Text("The 1221 component of Song's Problem 10.2 asks for the species of Cayley words avoiding the scattered pattern with two equal larger letters between two equal smaller letters. Exact rank means that every letter of the prescribed initial alphabet occurs. The unique rank-zero word is empty.")),
            Describe.Lean(
                DescribeId.Create("avoids"), DeclarationHandle.Create(Module + ".Avoids"),
                H("Scattered 1221 avoidance"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a function from positions to letters, each type equipped with a strict comparison, Avoids rules out four strictly increasing positions whose outer letters agree, whose inner letters agree, and whose outer letter is strictly smaller than the inner letter."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("avoid-on"), DeclarationHandle.Create(Module + ".AvoidOn"),
                H("Avoiders of a prescribed rank"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("On a linearly ordered position type X, AvoidOn X k consists of functions to Fin k that are surjective and satisfy Avoids. Surjectivity requires every prescribed rank to occur."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("avoid-rank"), DeclarationHandle.Create(Module + ".AvoidRank"),
                H("Ranked avoiders on standard positions"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("AvoidRank n k specializes AvoidOn X k to the position chain Fin n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("distinct-factor-def"), DeclarationHandle.Create(Module + ".DistinctFactor"),
                H("Distinctness between two cuts"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a word on Fin n with any letter type, DistinctFactor at natural cuts i and j is injectivity on the positions whose zero-based index is at least i and strictly below j. This definition includes the empty interval."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("last-minimum"), DeclarationHandle.Create(Module + ".last"),
                H("Final index of a nonempty minimum fiber"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For positive multiplicity s, last is the element of Fin s with zero-based index s minus one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("admissible"), DeclarationHandle.Create(Module + ".Admissible"),
                H("Legal masks for a parent word"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("Given a mask m inserting s positive copies of the minimum among p old letters and a parent word on Fin p with letters in Fin k, Admissible requires DistinctFactor at the first and last occupied old gaps. The numeric gap values are the cuts of that factor."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("avoids-insert-min"), DeclarationHandle.Create(Module + ".avoids_insertMin_iff"),
                H("Legal minimum insertion"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a mask m inserting s positive copies of the minimum among p old letters and any parent word v from Fin p to Fin k, the inserted word avoids 1221 exactly when v avoids 1221 and the old factor between the extreme occupied gaps has pairwise distinct letters. An occurrence in the inserted word either uses four old positions or uses two new minima around equal old letters. The extreme minima witness any repetition in that factor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("parts"), DeclarationHandle.Create(Module + ".Parts"),
                H("Admissible parent and mask pairs"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For length p, rank k and positive multiplicity s, Parts consists of pairs of an AvoidRank p k parent and a Mask p s that is Admissible for that parent."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("minimum-fiber-equiv"), DeclarationHandle.Create(Module + ".minimumFiberEquiv"),
                H("Deletion at fixed minimum multiplicity"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For positive s, minimumFiberEquiv identifies rank-(k + 1) avoiders of length p + s whose minimum occurs s times with Parts p s k. Deletion records the minimum positions and reads the lowered retained word. Insertion recovers both the original word and, under deletion, the original parent and mask by the Song1015 reassembly and recovery laws."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("decomposition"), DeclarationHandle.Create(Module + ".Decomposition"),
                H("Parent data grouped by multiplicity"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("Decomposition n k is the dependent sum over positive cuts s at most n of Parts at old length n minus s, minimum multiplicity s, and parent rank k."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("decompose"), DeclarationHandle.Create(Module + ".decompose"),
                H("Deletion on standard positions"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("At length n and exact rank k + 1, decompose groups avoiders by their positive minimum multiplicity and applies minimumFiberEquiv in each group. Its inverse rejoins the groups by restoring the recorded minimum fiber and raising the parent ranks."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("relabel"), DeclarationHandle.Create(Module + ".relabel"),
                H("Transport along an increasing bijection"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For linearly ordered position types X and Y, an order isomorphism e from X to Y gives an equivalence of rank-k avoiders. Forward transport precomposes the word with the inverse of e, and backward transport precomposes with e. Increasing maps preserve the position inequalities in Avoids."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("decompose-on"), DeclarationHandle.Create(Module + ".decomposeOn"),
                H("Minimum deletion and reassembly"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a finite linearly ordered X, decomposeOn identifies AvoidOn X (k + 1) with Decomposition at the cardinality of X and parent rank k. It transports to the standard position chain by increasing labels and then applies decompose. The inverse assembles the word and transports it back to X."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("decompose-natural"), DeclarationHandle.Create(Module + ".decompose_natural"),
                H("Naturality"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For an increasing bijection from a finite chain X to a finite chain Y and any rank-(k + 1) avoider on X, relabeling before decomposeOn gives the same data as applying decomposeOn on X and casting Decomposition along the induced equality of lengths. The two equivalences give the corresponding inverse square for reassembly."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prefix-profile"), DeclarationHandle.Create(Module + ".B"),
                H("The prefix repeated-letter profile"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a word on Fin n with any letter type and any natural cut t, B is the maximum of the one-based positions of left endpoints of equal-letter pairs whose right endpoint has zero-based index strictly below t. The left endpoint precedes the right endpoint. The empty maximum is zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("profile-bound"), DeclarationHandle.Create(Module + ".B_le_iff"),
                H("Bounding the prefix profile"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For any word on Fin n with any letter type and any natural cut t and bound b, B at t is at most b exactly when every equal-letter pair i < j with j strictly before t has one-based left endpoint i + 1 at most b."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("distinct-factor"), DeclarationHandle.Create(Module + ".distinctFactor_iff_B_le"),
                H("The profile criterion for a distinct factor"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For any word on Fin n with any letter type and any natural cuts i and j, DistinctFactor on the interval of zero-based positions from i inclusive to j exclusive is equivalent to B at j being at most i. A pair with both endpoints in that factor has one-based left endpoint greater than i."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("minima-seen"), DeclarationHandle.Create(Module + ".minimaSeen"),
                H("Number of minima before a cut"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a mask m on p old and s new positions and a natural cut t, minimaSeen counts the indices in Fin s whose positions under newPos m have zero-based index strictly below t."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("penultimate"), DeclarationHandle.Create(Module + ".penultimate"),
                H("Penultimate minimum before a cut"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a mask and a natural cut t, let h be minimaSeen at t. When h is at least two, penultimate is one plus the zero-based newPos of the minimum with enumeration index h minus two. For fewer than two minima it is zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("transition"), DeclarationHandle.Create(Module + ".transition"),
                H("Transition of a numerical profile"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a mask m, a natural-valued function d of natural cuts, and a natural output cut t, transition is the maximum of two values. It applies d at oldCut m t and relocates that value by m. The other value is penultimate m t."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("profile-transition-general"), DeclarationHandle.Create(Module + ".B_insertMin"),
                H("Profile after insertion at any natural cut"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a mask m inserting s minima, a parent word v from Fin p to Fin k, and any natural t, B of insertMin m v at t equals transition m (B v) t. An equal pair uses either two old letters or two minima. The oldCut_iff and relocate_pos lemmas transport the old contribution, and the final two visible minima realize the new contribution when present."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("profile-transition"), DeclarationHandle.Create(Module + ".B_insertMin_cut"),
                H("Profile after insertion at an output cut"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a mask m inserting s minima into a word v from Fin p to Fin k, take a natural cut t at most p + s. The old cut equals t minus the number of inserted minima strictly before t. The new profile at t is the maximum of the relocated old profile at that old cut and the one-based position of the penultimate minimum before t, with zero for a missing contribution."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bounded-profile"), DeclarationHandle.Create(Module + ".BState"),
                H("Profile state at fixed length"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a word of length n with any letter type, BState is B on all natural cuts from zero through n and zero at larger inputs. Its value everywhere is bounded by n, giving an element of Song1212.Profile n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("eligible"), DeclarationHandle.Create(Module + ".Eligible"),
                H("Masks realizing an output profile"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a positive cut s at most n, an old profile e at length n minus s and an output profile d at length n, Eligible consists of masks with s minima satisfying two tests. The old profile at the last occupied gap is at most the first gap, and transition from e equals d at every cut in Fin (n + 1)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("profile-fiber"), DeclarationHandle.Create(Module + ".ProfileFiber"),
                H("Avoiders of a specified profile"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a profile d of length n and exact rank k, ProfileFiber consists of AvoidRank n k words whose BState is d."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("profile-recurrence"), DeclarationHandle.Create(Module + ".profile_recurrence"),
                H("Cardinality recurrence for the profile fibers"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For every length n, parent rank k and output profile d of length n, the cardinality of ProfileFiber (k + 1) d is the sum over positive multiplicities s at most n and profiles e of length n minus s. Each summand is the cardinality of ProfileFiber k e times the cardinality of Eligible s e d. The proof restricts decompose to the specified output profile and groups its parent data by e."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("empty-word"), DeclarationHandle.Create(Module + ".emptyWord"),
                H("Empty ranked word"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("At length and rank zero, emptyWord is the function from Fin 0 to Fin 0 given by elimination from the empty type, equipped with its vacuous surjectivity and avoidance proofs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weight"), DeclarationHandle.Create(Module + ".weight"),
                H("Recursive weight of a profile"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For a length n, exact rank k and profile d of length n, weight is assigned by recursion on k. At rank zero it is one when n is zero and zero otherwise. At rank k + 1, it sums over positive multiplicities s at most n and parent profiles e at length n minus s, multiplying the rank-k weight of e at that length by the cardinality of Eligible s e d."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("profile-weights"), DeclarationHandle.Create(Module + ".weight_eq_card"),
                H("Counting by exact rank and profile"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("At every length n, exact rank k and length-n profile d, weight n k d equals the cardinality of ProfileFiber k d. The rank-zero count follows from the unique empty word and the impossibility of a nonempty word on an empty alphabet. The successor step uses profile_recurrence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rank-count"), DeclarationHandle.Create(Module + ".rankCount"),
                H("Sum of profile weights"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For length n and exact rank k, rankCount is the sum of weight n k d over all profiles d of length n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rank-count-eq-card"), DeclarationHandle.Create(Module + ".rankCount_eq_card"),
                H("Exact-rank count"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For every n and k, rankCount n k equals the cardinality of AvoidRank n k. Partitioning the avoiders by BState and replacing each fiber cardinality by its weight gives the equality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("avoidance-egf"), DeclarationHandle.Create(Module + ".avoidanceEGF"),
                H("Rank-refined exponential generating series"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("The coefficient of degree n of avoidanceEGF is a rational polynomial in the rank variable. It sums the monomials of rank degrees zero through n, each with rational coefficient rankCount n k divided by n factorial."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ranked-egf"), DeclarationHandle.Create(Module + ".coeff_avoidanceEGF"),
                H("Rank-refined coefficients"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For every n and k, the rank-degree k coefficient of the degree-n term of avoidanceEGF is the cardinality of AvoidRank n k, cast to the rationals and divided by n factorial. For k greater than n both sides are zero by surjectivity onto Fin k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unranked-egf-def"), DeclarationHandle.Create(Module + ".unrankedEGF"),
                H("Ordinary exponential generating series"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("unrankedEGF maps each rational polynomial coefficient of avoidanceEGF to its value at one, giving a formal power series over the rationals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("unranked-egf"), DeclarationHandle.Create(Module + ".coeff_unrankedEGF"),
                H("Coefficients of the avoidance species"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("For every n, the degree-n coefficient of unrankedEGF is the cardinality of the disjoint union of AvoidRank n k over k in Fin (n + 1) using the numeric rank of k, cast to the rationals and divided by n factorial. Evaluating the rank variable at one sums exactly those ranks."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("Determination of Cay(1221)"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(
                    Paragraph(Text("On finite chains, minimum deletion at every positive rank commutes with increasing bijections after transport along the induced equality of lengths. Its inverse gives natural reassembly. For a positive minimum multiplicity, insertion avoids 1221 exactly when the parent avoids 1221 and its profile at the last occupied gap is at most the first gap.")),
                    Paragraph(Text("At each output cut t at most the output length, the new profile is the maximum of the relocated old profile at t minus the number of minima before t and the penultimate-minimum contribution. The recurrence restricts the deletion equivalence to an output profile and sums over each positive mask size and parent profile. The resulting recursive weight is the cardinality of every exact-rank profile fiber.")),
                    Paragraph(Text("For every length and rank, the rank-refined series coefficient counts the corresponding exact-rank avoiders divided by the length factorial. For every length, the ordinary series coefficient counts the disjoint union of those avoiders over ranks zero through the length, with the same factorial normalization."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("song-2026-cayley-1221"), ResolutionKind.Proved)))));

    private static AssessedProvenance Provenance() =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"));
}

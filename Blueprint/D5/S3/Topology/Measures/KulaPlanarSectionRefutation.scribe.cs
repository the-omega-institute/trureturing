using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class KulaPlanarSectionRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/KulaPlanarSectionRefutation.";
    private static LibraryNoteRef Primary => LibraryNoteRef.Create("D5/L/Analysis/kulanowakowski2024planar");
    private static LibraryNoteRef Perfectness => LibraryNoteRef.Create("D5/L/Analysis/nymannsaenz1997psums");
    private static LibraryNoteRef Survey => LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement");
    private static Formula V(string name) => F.Id(name);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Real => Seq(Mathbb, Grp(V("R")));
    private static Formula Sequences => Seq(Nat, Sp, To, Sp, Real);
    private static Formula Bound(string name, Formula type) => Seq(Open, V(name), Sp, Colon, Sp, type, Close);
    private static Formula All(string name, Formula type) => Seq(Forall, Sp, Bound(name, type), Comma, Sp);
    private static Formula Some(string name, Formula type) => Seq(Exists, Sp, Bound(name, type), Comma, Sp);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Abs(Formula body) => Seq(Lvert, body, Rvert);
    private static Formula Arr => Seq(Sp, Rightarrow, Sp);
    private static Formula And => Seq(Sp, Land, Sp);
    private static Formula Term(string sequence) => Call(sequence, V("n"));
    private static Formula Next(string sequence) => Call(sequence, Seq(V("n"), Plus, D(1)));
    private static Formula Lambda(string name, Formula type, Formula body) =>
        Seq(Bound(name, type), Sp, Mapsto, Sp, body);
    private static Formula AbsoluteSummability(string sequence) =>
        Call("Summable", Lambda("n", Nat, Abs(Term(sequence))));
    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, Sp, second, Close);
    private static Formula Comprehension(string name, Formula type, Formula body) =>
        Seq(OpenBrace, V(name), Sp, Colon, Sp, type, Sp, Mid, Sp, body, CloseBrace);
    private static Formula Achievement => Call("achievement", V("x"), V("y"));
    private static Formula DigitSeries => Call("HasSum", Lambda("n", Nat,
        Seq(Term("d"), Sp, Term("a"))), V("z"));
    private static Formula DigitSet => Comprehension("z", Real,
        Seq(Some("d", Sequences), Par(Seq(All("n", Nat), Term("d"), Sp, InMacro, Sp, V("P"))),
            And, DigitSeries));
    private static Formula VerticalSection => Comprehension("z", Real,
        Seq(Pair(V("c"), V("z")), Sp, InMacro, Sp, Achievement));
    private static Formula ClaimBody() => new Formula.Aligned([
        Seq(All("x", Sequences), All("y", Sequences)),
        Seq(AbsoluteSummability("x"), Arr, AbsoluteSummability("y"), Arr),
        Seq(All("c", Real), Call("IsPSums", VerticalSection))
    ]);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A planar achievement section contains an isolated zero together with a closed interval.",
        H("A planar achievement section outside the class of P-sums"),
        Blocks(
            Paragraph(Text("Question 6.1 of Kula and Nowakowski asks whether a horizontal zero section of a planar absolutely convergent series can fail to be a set of P-sums. Problem 26 of Głąb and Prus-Wiśniowski asks whether every vertical section is a set of P-sums. Interchanging the two coordinates interchanges the section orientations.")),
            Describe.Lean(DescribeId.Create("achievement"), DeclarationHandle.Create(Owner + "achievement"),
                H("Actual planar achievement set"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(All("x", Sequences), All("y", Sequences)),
                    Seq(Achievement, Sp, Eq, Sp, Comprehension("p", Seq(Real, Times, Real),
                        Seq(Some("A", Call("Set", Nat)),
                            Call("HasSum", Lambda("n", V("A"), Call("x", Call("val", V("n")))), Call("fst", V("p"))),
                            And, Call("HasSum", Lambda("n", V("A"), Call("y", Call("val", V("n")))), Call("snd", V("p"))))))
                ]))),
                AssessedProvenance.FromLiterature(Primary),
                Blocks(Paragraph(Text("For every x y : ℕ → ℝ, achievement x y : Set (ℝ × ℝ) consists of every pair p with a single set A : Set ℕ such that HasSum (fun n : A => x n.val) p.1 and HasSum (fun n : A => y n.val) p.2. Arbitrary subsets of natural indices include empty, finite and infinite selections. Under absolute summability, the subtype sums agree with the source's Boolean indicator sums."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("is-p-sums"), DeclarationHandle.Create(Owner + "IsPSums"),
                H("Sets of P-sums"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(All("S", Call("Set", Real)), Call("IsPSums", V("S")), Sp, Leftrightarrow, Sp,
                        Some("P", Call("Finset", Real)), Some("a", Sequences)),
                    Seq(AbsoluteSummability("a"), And,
                        Par(Seq(All("n", Nat), Abs(Next("a")), Sp, Le, Sp, Abs(Term("a")),
                            And, D(0), Sp, Lt, Sp, Abs(Next("a")))), And),
                    Seq(V("S"), Sp, Eq, Sp, DigitSet)
                ]))),
                AssessedProvenance.FromLiterature(Primary),
                Blocks(Paragraph(Text("The finite alphabet P consists of real digits. The absolute values of the coefficients are summable, weakly decreasing and strictly positive at every successor. Every function d : ℕ → ℝ whose values lie in P is an allowed independent digit choice. The defining HasSum uses its actual convergent weighted series. Finite P supplies a uniform bound on the digit magnitudes, so absolute summability of a ensures convergence for every such function."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Owner + "claim"),
                H("Universal vertical section proposition"),
                StatementSource.FromAuthor(Disp(Seq(V("claim"), Sp, Leftrightarrow, Sp, ClaimBody()))),
                AssessedProvenance.FromLiterature(Survey),
                Blocks(Paragraph(Text("The closed proposition claim quantifies over all coordinate sequences with separately summable absolute values and all real section levels c. It asserts IsPSums {z | (c, z) ∈ achievement x y}. This is the vertical-section question in Problem 26."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("A vertical section refutes the universal proposition"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Par(ClaimBody())))),
                AssessedProvenance.FromRepo(Primary, Survey, Perfectness),
                Blocks(
                    Paragraph(Text("Use q(n) = 2^(-(n+1)) for n ≥ 0. The sequence (x,y) has head (1,−1) followed by the pair (q(n),q(n)) and (0,q(n)) at positions 2n+1 and 2n+2 in zero-based indexing. Both coordinate series are absolutely summable.")),
                    Paragraph(Text("The same section can also be derived from Kula and Nowakowski's §3, Example 1(b) with n = m = 1. Their unit-square series with the two prepended terms (1,1) and (−1,1) has achievement set consisting of four translates of the unit square. Apply their linear-image construction with F(u,v) = (v,2u+v). The line 2u+v = 0 meets the original square at the origin and the square shifted by (−1,1) in the segment u = −v/2 for 1 ≤ v ≤ 2. The other squares lie strictly on the positive side. The resulting horizontal zero section is {0} ∪ [1,2].")),
                    Paragraph(Text("For every subset A, the proof regroups the two actual subtype sums into the head term and dyadic pairs. The first-coordinate tail lies in [0,1] and is bounded above by the nonnegative second-coordinate tail. If the head is absent and the second coordinate is zero, these inequalities force the first coordinate to equal zero. If the head is present, the first coordinate lies in [1,2].")),
                    Paragraph(Text("The empty subset yields (0,0). For each z ∈ [1,2], Real.ofDigits_SurjOn supplies binary digits for z−1, including both endpoints. The subset includes the head and exactly one of each dyadic pair, choosing the first position for digit one and the second for digit zero. The second-coordinate tail is the sum of q, equal to one. The first-coordinate tail is z−1. The kernel-checked horizontal_section equality is therefore {z | (z,0) ∈ achievement x y} = {0} ∪ [1,2]. The proof vertical_swap interchanges the two HasSum witnesses on the same subset and obtains the same vertical section for achievement y x.")),
                    Paragraph(Text("The no-isolated-points argument is that of Nymann–Sáenz, The topological structure of the set of P-sums of a sequence, Theorem 2.3, p. 308 (DOI 10.5486/pmd.1997.1808). Their perfectness theorem uses at least two distinct digits and the source's nonzero, ordered coefficient magnitudes. Suppose the interval together with zero had a finite independent-digit presentation. The representations of zero and one ensure the alphabet is nonempty and has two distinct digits. If nonzero coefficients occur arbitrarily late, absolute summability and a uniform finite alphabet bound allow a single changed digit at a sufficiently late nonzero coefficient. Mathlib's HasSum.update provides the new convergent sum, which differs from zero by a nonzero amount of absolute value less than one, contradicting the section equality. If the coefficients eventually vanish, every sum is determined by a finite prefix of digits from a finite alphabet. The resulting finite range cannot contain [1,2]. Thus even arbitrary ordering and zero coefficients cannot produce the section.")),
                    Paragraph(Text("The theorem result : ¬ claim gives a negative answer to Problem 26. Its horizontal witness gives an affirmative answer to Question 6.1."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("glab-2025-planar-section-psums"),
                    ResolutionKind.Refuted)))));
}

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class MarchwickiCentrePrefixDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/MarchwickiCentrePrefix.";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Analysis/marchwicki2026centrecantorval");
    private static Formula V(string name) => F.Id(name);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Real => Seq(Mathbb, Grp(V("R")));
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Bound(string name, Formula type) => Par(Seq(V(name), Colon, Sp, type));
    private static Formula All(string name, Formula type) => Seq(Forall, Sp, Bound(name, type), Comma, Sp);
    private static Formula Arr => Seq(Sp, Rightarrow, Sp);
    private static Formula Iff => Seq(Sp, Leftrightarrow, Sp);
    private static Formula And => Seq(Sp, Land, Sp);
    private static Formula Or => Seq(Sp, Lor, Sp);
    private static Formula Mem(Formula x, Formula s) => Seq(x, Sp, InMacro, Sp, s);
    private static Formula Normalized => Seq(All("a", Seq(Nat, Sp, To, Sp, Real)),
        Call("HasSum", V("a"), D(1)), Arr,
        Par(Seq(All("i", Nat), D(0), Sp, Le, Sp, Call("a", V("i")))), Arr);
    private static Formula Sum(Formula p) => Call("indexedSum", V("a"), p);
    private static Formula Centre(Formula p) => new Formula.Fraction(p, D(2));
    private static Formula Half => Centre(V("p"));
    private static Formula Radius => Seq(V("p"), Sp, Cdot, Sp, Call("remaining", V("a"), V("n")));
    private static Formula Prefix => Call("prefixValues", V("a"), V("p"), V("n"));
    private static Formula Cover(Formula s, Formula r) => Call("intervalCover", s, r);
    private static Formula Icc(Formula l, Formula h) => Call("Icc", l, h);
    private static Formula Subset(Formula s, Formula t) => Seq(s, Sp, Subseteq, Sp, t);
    private static Formula Interior(Formula p) => Mem(Centre(p), Call("interior", Sum(p)));
    private static Formula Margin => Seq(All("n", Nat), All("u", Real), All("v", Real),
        Call("Consecutive", Prefix, V("u"), V("v")), Arr,
        Radius, Sp, Lt, Sp, Seq(V("v"), Sp, Minus, Sp, V("u")), Arr,
        Half, Sp, Lt, Sp, V("v"), Arr,
        Seq(Half, Sp, Plus, Sp, V("delta")), Sp, Le, Sp, Seq(V("u"), Sp, Plus, Sp, Radius));

    private static Formula CoverEquality() => Disp(new Formula.Aligned([
        Seq(Normalized, All("p", Nat), Sum(V("p")), Eq),
        Call("iInter", Seq(Bound("n", Nat), Sp, Mapsto, Sp, Cover(Prefix, Radius)))
    ]));

    private static Formula FiniteGap() => Disp(new Formula.Aligned([
        Seq(All("s", Call("Finset", Real)), All("r", Real), All("b", Real),
            All("l", Real), All("h", Real)),
        Seq(D(0), Sp, Le, Sp, V("r"), Arr, Mem(D(0), V("s")), Arr, Mem(V("b"), V("s")), Arr),
        Seq(D(0), Sp, Le, Sp, V("l"), Arr, V("l"), Sp, Lt, Sp, V("h"), Arr,
            V("h"), Sp, Le, Sp, Seq(V("b"), Sp, Plus, Sp, V("r")), Arr),
        Seq(Subset(Icc(V("l"), V("h")), Cover(V("s"), V("r"))), Iff),
        Seq(All("u", Real), All("v", Real), Call("Consecutive", V("s"), V("u"), V("v")), Arr,
            V("r"), Sp, Lt, Sp, Seq(V("v"), Sp, Minus, Sp, V("u")), Arr, V("l"), Sp, Lt, Sp, V("v"), Arr,
            V("h"), Sp, Le, Sp, Seq(V("u"), Sp, Plus, Sp, V("r")))
    ]));

    private static Formula FixedRadius() => Disp(new Formula.Aligned([
        Seq(Normalized, All("p", Nat), All("delta", Real)),
        Seq(D(0), Sp, Lt, Sp, V("delta"), Arr, V("delta"), Sp, Le, Sp, Half, Arr),
        Seq(Subset(Icc(Seq(Half, Sp, Minus, Sp, V("delta")), Seq(Half, Sp, Plus, Sp, V("delta"))), Sum(V("p"))), Iff),
        Margin
    ]));

    private static Formula CentreCriterion() => Disp(new Formula.Aligned([
        Seq(Normalized, All("p", Nat), D(0), Sp, Lt, Sp, V("p"), Arr),
        Seq(Interior(V("p")), Iff,
            Exists, Sp, Bound("delta", Real), Comma, Sp, D(0), Sp, Lt, Sp, V("delta"), And,
            V("delta"), Sp, Le, Sp, Half, And, Open),
        Seq(Margin, Close)
    ]));

    private static Formula Parity(Formula p, byte r) => Seq(Call("mod", p, D(2)), Sp, Eq, Sp, D(r));

    private static Formula ParityTails() => Disp(new Formula.Aligned([
        Normalized,
        Seq(Par(Seq(All("p", Nat), D(0), Sp, Lt, Sp, V("p"), Arr, Neg, Sp, Par(Interior(V("p"))))), Or, Open),
        Seq(Exists, Sp, Bound("e", Nat), Sp, Bound("o", Nat), Comma, Sp,
            D(0), Sp, Lt, Sp, V("e"), And, Parity(V("e"), 0), And, D(0), Sp, Lt, Sp, V("o"), And, Parity(V("o"), 1), And, Open),
        Seq(All("p", Nat), D(0), Sp, Lt, Sp, V("p"), Arr, Par(Seq(Interior(V("p")), Iff,
            Par(Seq(Parity(V("p"), 0), And, V("e"), Sp, Le, Sp, V("p"))), Or,
            Par(Seq(Parity(V("p"), 1), And, V("o"), Sp, Le, Sp, V("p"))))), Close, Close)
    ]));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact ordered-prefix criterion characterizes every positive power whose indexed achievement sum contains a centre interval.",
        H("The fixed-set clause of Marchwicki's Question 4.8"),
        Blocks(
            Paragraph(Text("The third clause of Question 4.8 in arXiv:2612.25562v1 asks which positive Minkowski powers of a fixed central Cantor set contain an interval around their centre. Section 1.3 represents such a set as the achievement set of a positive strictly fast-convergent series of total one. The criterion below applies to every nonnegative series with HasSum a 1.")),
            Paragraph(Text("The indexedSum(a,p) consists of sums of p independently chosen convergent subseries of a, with each subseries indexed by an arbitrary subset of the natural numbers. Equivalently its values come from count streams taking values 0 through p. The finite set prefixValues(a,p,n) contains their weighted sums at indices strictly below n. Its use of a Finset identifies duplicate prefix values. The empty prefix has value zero. The function remaining(a,n) is one minus the sum of the first n terms, which equals the remaining series mass.")),
            Describe.Lean(DescribeId.Create("exact-prefix-cover"), DeclarationHandle.Create(Owner + "minkowski_eq_iInter_prefixCover"),
                H("Intersection of closed prefix covers"),
                StatementSource.FromAuthor(CoverEquality()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The intervalCover(s,r) is the union over all u in s of the closed intervals from u to u+r. Splitting a convergent count stream at n gives one prefix and a remainder between zero and p times remaining(a,n). Conversely each prefix value is itself realized in the actual sum by setting all subsequent counts to zero.")),
                    Paragraph(Text("The count-stream space is compact as a product of finite discrete spaces. Summable domination by the sequence p times a gives continuity of its sum map. The actual indexed sum is its compact image. A point in every finite cover lies within the remaining interval length of an actual prefix value. That length tends to zero, so closedness gives membership in the actual sum."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-gap-equivalence"), DeclarationHandle.Create(Owner + "finite_gap_iff"),
                H("Exact criterion for a finite union of closed equal-length intervals"),
                StatementSource.FromAuthor(FiniteGap()), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Consecutive(s,u,v) means u and v both occur in s, u is strictly below v, and no value of s lies strictly between them. If r is strictly smaller than v-u, the open gap between u+r and v is uncovered. That gap meets the nondegenerate closed interval from l to h exactly when v exceeds l and u+r is strictly below h.")),
                    Paragraph(Text("Conversely for an uncovered x in the proposed interval, take the largest prefix value at most x and the least prefix value strictly above x. The given endpoints guarantee these exist. They are consecutive, and x is strictly between the left interval's right endpoint and the right prefix value. This contradicts the gap condition. Equality of the two interval endpoints at a touching pair produces no gap, and equality of u+r with h permits coverage at the endpoint."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-radius-equivalence"), DeclarationHandle.Create(Owner + "centre_interval_iff"),
                H("Exact fixed positive radius"),
                StatementSource.FromAuthor(FixedRadius()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The prefix endpoints zero and p times the sum of the first n terms are available at every n. Complementing each digit count j to p-j maps a prefix value to the opposite prefix. Consequently the finite cover is invariant under reflection x to p-x.")),
                    Paragraph(Text("The finite-gap equivalence applies to the right half of the proposed centre interval. Reflection gives the left half, and intersecting the covers gives the actual indexed sum. The condition applies at n=0 as well, where the sole prefix zero gives the whole interval from zero to p."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("centre-interior-criterion"), DeclarationHandle.Create(Owner + "centre_interior_iff"),
                H("Uniform positive margin characterizes the centre interior"),
                StatementSource.FromAuthor(CentreCriterion()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("An interior neighbourhood contains a symmetric closed interval of some positive radius at most p/2. Conversely such an interval makes its centre interior. The radius in the criterion precedes the universal quantifier over n, so the identical positive margin must hold at every finite depth.")),
                    Paragraph(Text("Only finite prefix values and the remaining mass enter each depth's test. The criterion quantifies over every depth for a general real sequence. Finite termination would require additional hypotheses or information about the sequence."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("marchwicki-2026-question-4-8-fixed-set"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("parity-tails"), DeclarationHandle.Create(Owner + "centre_powers_empty_or_parity_tails"),
                H("The fixed set of successful powers"),
                StatementSource.FromAuthor(ParityTails()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Remark 4.4(1) gives persistence when the power increases by two. Adding the value one from the twofold sum translates an existing centre interval by one. Repetition then gives every subsequent power of the same parity.")),
                    Paragraph(Text("If any power p has a centre interval of radius delta, multiplying every count by a positive integer m places the interval scaled by m inside the mp-fold sum. Choose m even and large enough that m times delta exceeds one half. The mp-fold sum then has a centre interval and adding zero from the original achievement set gives a centre interval in the odd power mp+1. Both parity classes therefore have least successful powers whenever any power succeeds. The uniform prefix criterion selects those powers for the given sequence."))),
                DescribeRole.Theorem))));
}

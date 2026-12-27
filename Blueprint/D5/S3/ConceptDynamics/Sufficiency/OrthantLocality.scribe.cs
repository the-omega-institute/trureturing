using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class OrthantLocalityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/OrthantLocality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In every dimension, local full-orthant descent is decided by one hole per neighbour block.",
        H("Orthant Locality in Any Dimension: the Hole Criterion"),
        Blocks(
            Paragraph(Text(
                "Fix integers n ≥ 0 and d ≥ 0. The cells are the integer points of the cube "
                    + "{0, …, 2n−1}^d, and dist is the Manhattan distance between cells. For a "
                    + "label J in {0,1}^d, the block B_J holds the cells p with p_k ≥ n exactly "
                    + "when J_k = 1, so the cube splits into 2^d blocks of side n. A state x gives "
                    + "one bit to every cell. The readout U(x)_J is true when every cell of B_J "
                    + "carries 1. The coarse map G takes a block labelling b to the labelling "
                    + "whose value at J is the OR of b over the labels at Hamming distance at most "
                    + "one from J. A cell map T is ρ-local when T(x)_p depends only on the bits of "
                    + "x at cells within distance ρ of p. The task is to realize G∘U as U∘T, on "
                    + "every state, with a ρ-local T. For d = 3 these are the definitions of "
                    + "WideOctantLocality, and the least radius found here agrees with the "
                    + "radius 2n−1+⌊n/2⌋ proved there.")),
            Describe.Lean(
                DescribeId.Create("orthant-locality-hole-criterion"),
                DeclarationHandle.Create(Prefix + "realizable_iff_holeRadius"),
                H("One hole per neighbour block decides realizability"),
                StatementSource.FromAuthor(Criterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here e_i is the label with a single 1 at coordinate i, and B_0 is the "
                            + "block of the cells with every coordinate below n. The right-hand "
                            + "side asks that for one hole h_0 in B_0 and one hole h_i in each "
                            + "neighbour block B_{e_i}, some cell of B_0 sees all d+1 holes "
                            + "within distance ρ.")),
                    Paragraph(Text(
                        "The general criterion NonlinearOctantLocality.realizes_iff says that a "
                            + "family of local Boolean outputs computes an OR of block ANDs "
                            + "exactly when every choice of one hole per input block is seen by "
                            + "a single output. Applied to the cells of each target block J and "
                            + "the blocks of its closed neighbourhood, it turns realizability "
                            + "into a hole condition at every J. Reflecting the coordinates "
                            + "listed in J, q_k to 2n−1−q_k, preserves distances, sends B_J to "
                            + "B_0 and sends the neighbours of J to the neighbours of 0, so the "
                            + "condition at block 0 implies it everywhere."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthant-locality-least-radius"),
                DeclarationHandle.Create(Prefix + "holeRadius_iff_localityRadius_le"),
                H("The least radius is attained and every larger radius works"),
                StatementSource.FromAuthor(LeastRadius()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Holes(n,d,ρ) denotes the right-hand side of the hole criterion, and "
                            + "r(n,d) is the least ρ for which a ρ-local T with U∘T = G∘U "
                            + "exists. The hole condition is monotone in ρ and holds once ρ is "
                            + "at least 2dn, because no two cells are farther apart than that. So "
                            + "the least radius exists and satisfies the condition, and the "
                            + "realizable radii are exactly those with ρ ≥ r(n,d)."))),
                DescribeRole.Theorem)),
        []));

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Name(name), [.. args]);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula ForAllNat(params Formula[] names) =>
        Seq(Forall, Sp, Seq(names), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp);

    private static Formula HoleSide()
    {
        Formula h = F.Id("h"), i = F.Id("i"), d = F.Id("d"), p = F.Id("p"), b = F.Id("B");
        Formula blockZero = Sub(b, D(0));
        return Seq(Forall, Sp, Sub(h, D(0)), Sp, InMacro, Sp, blockZero, Comma, Sp,
            Forall, Sp, Sub(Paren(Seq(Sub(h, i), Sp, InMacro, Sp, Sub(b, Sub(F.Id("e"), i)))),
                Grp(D(1), Sp, Le, Sp, i, Sp, Le, Sp, d)), Comma, Sp,
            Exists, Sp, p, Sp, InMacro, Sp, blockZero, Comma, Sp,
            Max, Underscore, Grp(D(0), Sp, Le, Sp, i, Sp, Le, Sp, d), Sp,
            Apply("dist", p, Sub(h, i)), Sp, Le, Sp, Rho);
    }

    private static Formula Criterion()
    {
        Formula t = F.Id("T"), u = F.Id("U"), g = F.Id("G");
        return Disp(new Formula.Aligned([
            Seq(ForAllNat(F.Id("n"), Comma, Sp, F.Id("d"), Comma, Sp, Rho),
                Paren(Seq(Exists, Sp, t, Comma, Sp, Apply("Local", Rho, t), Sp, Land, Sp,
                    u, Sp, Circ, Sp, t, Sp, Eq, Sp, g, Sp, Circ, Sp, u)), Sp, Leftrightarrow),
            Paren(HoleSide()),
        ]));
    }

    private static Formula LeastRadius()
    {
        Formula n = F.Id("n"), d = F.Id("d");
        return Disp(Seq(ForAllNat(n, Comma, Sp, d, Comma, Sp, Rho),
            Apply("Holes", n, d, Rho), Sp, Leftrightarrow, Sp,
            new Formula.Apply(F.Id("r"), [n, d]), Sp, Le, Sp, Rho));
    }
}

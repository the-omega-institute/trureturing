using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class BoundaryCapacityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/BoundaryCapacity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The refined cooperative fill-time bound has an exact finite-box attainment criterion at positive even widths.",
        H("Finite Boundary Capacity for Cooperative Fill Time"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("polycube-boundary-capacity-support-allocation"),
                DeclarationHandle.Create(Prefix + "allocate_with_support"),
                H("Bounded integral allocation with maximal active designated support"),
                StatementSource.FromAuthor(AllocationSupport()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a finite index type, nonnegative capacities c, designated subset B with strictly positive "
                            + "capacity on every member, and demand n at most the total capacity, there are integral "
                            + "magnitudes a bounded by c with sum n and exactly min(card(B),n) active indices in B. "
                            + "If n is at most card(B), use n members of B with one unit each. Otherwise assign one to "
                            + "each member of B and allocate the residual demand via the ordered margin theorem. "
                            + "The odd-width sign criterion also uses this allocation with sign-selected capacities."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-boundary-capacity-criterion"),
                DeclarationHandle.Create(Prefix + "capacity_criterion"),
                H("Sufficient capacity for all widths and necessary capacity at even widths"),
                StatementSource.FromAuthor(Criterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use the wall-free rectangular model of CooperativeFillTime with positive width w "
                            + "and block distance D. Initial lit sites are exactly the union of a nonempty set of whole source blocks. "
                            + "Let L and R be the nonnegative target margins along each axis, and let k count axes with both margins positive. "
                            + "The capacity c of an axis is min(L,R) if both are positive, and max(L,R) otherwise. "
                            + "Let C be the sum of these capacities. The refined lower threshold T is "
                            + "wD-min(k,D) floor(w/2). All source sets in the statement fit inside the rectangle and have nearest coarse distance D.")),
                    Paragraph(Text(
                        "If D is at most k, allocate one unit to D bilateral axes. If D exceeds k, allocate one unit "
                            + "to every bilateral axis, then distribute the remaining D-k units within the residual capacities. "
                            + "The integral distribution uses the ordered margin allocation theorem with two rows: "
                            + "one row has demand D-k, the other exhausts the unused residual column capacity. "
                            + "The source set uses all admissible sign choices of those fixed magnitudes. At every target voxel "
                            + "choose the sign saving at least floor(w/2) on every used bilateral axis. "
                            + "The refined lower bound gives the matching time.")),
                    Paragraph(Text(
                        "For w=2m with m positive, choose the probe on each bilateral axis at middle coordinate m "
                            + "if the positive side's margin is smaller or equal, and m-1 otherwise. "
                            + "On the other axes choose the outward endpoint. "
                            + "When D exceeds k, attaining the threshold forces some source at distance exactly D "
                            + "and forces the maximal saving m on every bilateral axis. The chosen midpoint forces "
                            + "that source's displacement toward the smaller margin. Summing its coordinate magnitudes gives D at most C. "
                            + "For D at most k the same capacity inequality follows from each bilateral axis having positive capacity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-boundary-capacity-odd-counterexample"),
                DeclarationHandle.Create(Prefix + "odd_counterexample"),
                H("Odd width can attain the bound beyond the capacity sum"),
                StatementSource.FromAuthor(OddCounterexample()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For dimension two and width three, take margins L=(1,1), R=(2,2) and source displacements "
                            + "(2,-1) and (-1,2). The nearest source distance D is three, the capacity C is two, and there are "
                            + "two bilateral axes. At target coordinate (x,y), with each coordinate between zero and two, "
                            + "the two source-block distances are 7-x+y and 7+x-y. Their minimum is 7-|x-y|. "
                            + "Thus the first full target tick is seven, attaining 3D-min(2,D) despite D>C. "
                            + "The odd-width midpoint ties the two directions and does not force a smaller-margin sign."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula AllocationSupport()
    {
        var b = F.Id("B");
        var c = F.Id("c");
        var n = F.Id("n");
        var a = F.Id("a");
        return Disp(new Formula.Aligned([
            Seq(Apply("PositiveOn", c, b), Sp, Land, Sp, n, Sp, Le, Sp, Apply("Total", c), Sp, Rightarrow, Sp,
                Exists, Sp, a, Comma, Sp, Apply("BoundedBy", a, c), Sp, Land, Sp),
            Seq(Apply("Total", a), Eq, n, Sp, Land, Sp, Apply("SupportCount", a, b), Eq,
                Apply("min", Apply("card", b), n)),
        ]));
    }

    private static Formula Criterion()
    {
        var w = F.Id("w");
        var d = F.Id("D");
        var c = F.Id("C");
        var s = F.Id("S");
        var n = F.Id("n");
        var threshold = F.Id("T");
        return Disp(new Formula.Aligned([
            Seq(Open, d, Sp, Le, Sp, c, Sp, Rightarrow, Sp, Exists, Sp, s, Comma, Sp,
                Apply("Admissible", s, d), Sp, Land, Sp, Forall, Sp, n, Comma, Sp,
                Apply("FullAfter", s, n), Sp, Leftrightarrow, Sp, threshold, Sp, Le, Sp, n, Close, Sp, Land),
            Seq(Open, Apply("Even", w), Sp, Land, Sp, Open, Exists, Sp, s, Comma, Sp,
                Apply("Admissible", s, d), Sp, Land, Sp, Apply("FullAfter", s, threshold),
                Close, Sp, Rightarrow, Sp, d, Sp, Le, Sp, c, Close),
        ]));
    }

    private static Formula OddCounterexample()
    {
        var s = F.Id("S");
        var n = F.Id("n");
        return Disp(new Formula.Aligned([
            Seq(Exists, Sp, F.Id("L"), Comma, Sp, F.Id("R"), Comma, Sp, s, Comma, Sp,
                Apply("Admissible", s, D(3)), Sp, Land, Sp, F.Id("C"), Eq, D(2), Sp, Land, Sp,
                F.Id("k"), Eq, D(2), Sp, Land),
            Seq(Open, Forall, Sp, n, Comma, Sp, Apply("FullAfter", s, n), Sp, Leftrightarrow, Sp, D(7), Sp, Le, Sp, n, Close),
        ]));
    }
}

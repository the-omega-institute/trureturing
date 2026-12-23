using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class CooperativeFillTimeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/CooperativeFillTime.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fine target fill time can improve on its nearest-source block estimate by a sharp amount.",
        H("Sharp Cooperative Fill Time in Wall-Free Manhattan Grids"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("polycube-cooperative-fill-time-bounds"),
                DeclarationHandle.Create(Prefix + "actual_bounds"),
                H("Universal wall-free fill-time bounds"),
                StatementSource.FromAuthor(Bounds()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "In dimension d, take a wall-free finite rectangular grid of blocks "
                            + "of positive integer width w, with target coarse coordinate zero. "
                            + "Initially the lit sites are exactly the union of a nonempty set "
                            + "S of source blocks contained in the box. The nearest source-block "
                            + "Manhattan distance is D. Each fine step preserves lit "
                            + "sites and lights their face neighbors that lie in the box. "
                            + "Let FullAfter(n) mean that the target block is full at step n.")),
                    Paragraph(Text(
                        "A move of one coordinate toward a source gives a shortest Manhattan "
                            + "path inside the rectangle. Thus fine dilation is exactly metric "
                            + "reachability. Clamping each target coordinate to the source interval "
                            + "computes the distance to that source block. A source at distance D "
                            + "is within fine distance wD from every target voxel.")),
                    Paragraph(Text(
                        "At the middle target coordinate floor(w/2) in each axis, a source "
                            + "of coarse distance L saves at most floor(w/2) in each nonzero "
                            + "displacement component. It has at most min(d,L) nonzero components. "
                            + "The resulting lower bound wL-min(d,L) floor(w/2) is nondecreasing in L, "
                            + "so even the more distant sources obey the threshold at L=D. On an axis with positive room on at most one side, choose the outward endpoint of the target, giving zero saving on that axis. Let k count axes with positive room on both sides. The bound holds with d replaced by k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-reflected-fill-time"),
                DeclarationHandle.Create(Prefix + "reflected_fill_iff"),
                H("Exact fill time for independently reflected source blocks"),
                StatementSource.FromAuthor(ReflectedCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Choose a nonnegative integer magnitude a along each axis. Include "
                            + "all source-block displacements with these magnitudes and "
                            + "independent signs. Both margins of the target must fit their "
                            + "respective magnitude. Let A be the sum of the magnitudes, "
                            + "and k the number of their nonzero entries.")),
                    Paragraph(Text(
                        "At fine coordinate t on an active axis, choose the source sign "
                            + "that saves max(t,w-1-t) against the coarse estimate. The signs "
                            + "can be chosen independently, and the smallest saving across "
                            + "all target coordinates is floor(w/2) per active axis. A middle "
                            + "voxel supplies the matching lower bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-cooperative-fill-time-sharp"),
                DeclarationHandle.Create(Prefix + "actual_sharp"),
                H("Attainment of the universal fill-time bound"),
                StatementSource.FromAuthor(Sharp()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For positive dimension d and width w, let k be min(d,D). For D>0 "
                            + "use k active axes. Assign D-k+1 to the first and one to "
                            + "each other active axis, with zero on the rest. For D=0 "
                            + "all magnitudes are zero. If both margins fit these "
                            + "magnitudes, independent reflections attain the universal "
                            + "lower threshold at every step count.")),
                    Paragraph(Text(
                        "With d=2, both magnitudes one and w=2, the four corner sources "
                            + "of the three-by-three block grid fill the central target "
                            + "after two fine ticks while wD equals four. The admitted "
                            + "geometry is a wall-free rectangle, and the attaining "
                            + "construction requires the stated room."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-cooperative-source-sum"),
                DeclarationHandle.Create(Prefix + "source_sum"),
                H("Coordinate saving identity"),
                StatementSource.FromAuthor(SourceSum()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For source displacement s and target fine coordinate t at width w, the distance to "
                            + "the source block adds to the sum of coordinate savings to equal w times its coarse "
                            + "Manhattan distance. Each coordinate saving is t on a positive displacement, "
                            + "w-1-t on a negative displacement, and zero for zero displacement. "
                            + "Each saving is bounded by the corresponding coarse-axis estimate, so the "
                            + "natural-number subtraction in the distance is exact."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("polycube-cooperative-fill-distance-bridge"),
                DeclarationHandle.Create(Prefix + "fullAfter_iff_fillBy"),
                H("Fullness and source distance in the actual box"),
                StatementSource.FromAuthor(DistanceBridge()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take positive block width w and a finite wall-free rectangle containing the target "
                            + "and every source displacement in S. Initially exactly the entire blocks in S "
                            + "are lit. The target is full after n closed face-neighbor ticks if and only if "
                            + "every target voxel has a source block whose distance from that voxel is at most n. "
                            + "The statement also allows an empty source set. Shortest coordinatewise paths "
                            + "stay in the box, and clamping to source intervals attains the coordinate distance."))),
                DescribeRole.Theorem))));

    private static Formula SourceSum()
    {
        var s = F.Id("s");
        var t = F.Id("t");
        var w = F.Id("w");
        return Disp(Seq(Apply("SourceDist", s, t), Sp, Plus, Sp, Apply("SumSaving", s, t),
            Sp, Eq, Sp, w, Apply("CoarseDist", s)));
    }

    private static Formula DistanceBridge()
    {
        var s = F.Id("S");
        var n = F.Id("n");
        var w = F.Id("w");
        return Disp(Seq(Apply("FullAfter", s, n), Sp, Leftrightarrow, Sp, Apply("FillBy", s, n, w)));
    }

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Threshold(Formula d, Formula w, Formula dist) =>
        Seq(w, dist, Sp, Minus, Sp, Apply("min", d, dist),
            Apply("floor", new Formula.Fraction(w, D(2))));

    private static Formula Bounds()
    {
        Formula d = F.Id("d");
        Formula w = F.Id("w");
        Formula n = F.Id("n");
        Formula dist = F.Id("D");
        Formula bilateral = F.Id("k");
        return Disp(new Formula.Aligned([
            Seq(Open, Forall, Sp, n, Comma, Sp, Apply("FullAfter", n),
                Sp, Rightarrow, Sp, Threshold(bilateral,w,dist), Sp, Le, Sp, n, Close, Sp, Land),
            Seq(Open, Forall, Sp, n, Comma, Sp, Apply("FullAfter", n),
                Sp, Rightarrow, Sp, Threshold(d,w,dist), Sp, Le, Sp, n, Close, Sp,
                Land, Sp, Apply("FullAfter", Seq(w,dist))),
        ]));
    }

    private static Formula ReflectedCriterion()
    {
        Formula w = F.Id("w");
        Formula a = F.Id("A");
        Formula k = F.Id("k");
        Formula n = F.Id("n");
        return Disp(Seq(Apply("FullAfterReflected", n), Sp, Leftrightarrow, Sp,
            w, a, Sp, Minus, Sp, k, Apply("floor", new Formula.Fraction(w, D(2))),
            Sp, Le, Sp, n));
    }

    private static Formula Sharp()
    {
        Formula d = F.Id("d");
        Formula w = F.Id("w");
        Formula n = F.Id("n");
        Formula dist = F.Id("D");
        Formula s = F.Id("S");
        return Disp(new Formula.Aligned([
            Seq(Exists, Sp, s, Comma, Sp, Apply("ContainedSources", s), Sp, Land, Sp, Apply("Closest", s, dist), Sp, Land),
            Seq(Open, Forall, Sp, n, Comma, Sp, Apply("FullAfter", s, n), Sp,
                Leftrightarrow, Sp, Threshold(d,w,dist), Sp, Le, Sp, n, Close),
        ]));
    }
}

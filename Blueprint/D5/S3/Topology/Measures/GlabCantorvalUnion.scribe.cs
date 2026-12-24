using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class GlabCantorvalUnionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/GlabCantorvalUnion.";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement");
    private static Formula V(string name) => F.Id(name);
    private static Formula Total => new Formula.Fraction(D(9), D(5));
    private static Formula Positive(string name) => Seq(Open, Forall, Sp, V("n"), Comma, Sp, D(0), Lt,
        Call(name, V("n")), Close);

    private static Formula Statement() => new Formula.Aligned([
        Seq(Positive("x"), Sp, Land, Sp, Positive("y"), Sp, Land, Sp,
            Call("HasSum", V("x"), Total), Sp, Land, Sp, Call("HasSum", V("y"), Total), Sp, Land),
        Seq(Call("IsCantorval", V("E")), Sp, Land, Sp, Call("IsCantorval", V("F")), Sp, Land),
        Seq(V("E"), Sp, Neq, Sp, V("F"), Sp, Land, Sp,
            V("E"), Sp, Cup, Sp, V("F"), Sp, Eq, Sp, Call("Icc", D(0), Total))
    ]);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two distinct achievable Cantorvals have union equal to the closed interval from 0 to 9/5.",
        H("Two achievable Cantorvals cover an interval"),
        Blocks(
            Paragraph(Text("Głąb and Prus-Wiśniowski ask in Problem 20 whether two achievable Cantorvals can have an interval as their union.")),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("An explicit pair for Problem 20"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The first sequence x consists of blocks (4, 3, 2) multiplied by successive positive powers of q = 1/6. The second sequence y starts with 6/5 and continues with x scaled by r = 1/3. The sets E and F are respectively subsums(x) and subsums(y). Each point in a subsum set is a HasSum value on a subset of the original natural-number indices. Both positive series have total T = 9/5.")),
                    Paragraph(Text("A block gives one of the digits 0, 2, 3, 4, 5, 6, 7, 9. Adding two to each ordinary base-six digit gives the interval I = [2/5, 7/5] inside E. Choosing whether to take the head of y gives F as the union of rE and 6/5 + rE. The hulls of these copies are [0, 3/5] and [6/5, 9/5]. Thus 9/10 belongs to E and lies outside F.")),
                    Paragraph(Text("Zero prefixes give q^k I in E and r q^k I in F. At each depth the intervals at scales q^(k+1), r q^k, and q^k overlap in that order, giving a band from q^(k+1) times 2/5 to q^k times 7/5. These bands cover all positive points up to 7/5. The empty selection gives zero, and complementing selected indices reflects each set by z ↦ T − z, completing the cover.")),
                    Paragraph(Text("Both sets are compact. In E the gap from T q^k to 2 q^k has attained endpoints for each k ≥ 1. A zero prefix of length k gives a value at most the lower endpoint, and any earlier nonzero digit contributes at least the upper endpoint. The interval q^k I lies between this gap and the next smaller one. These gaps and intervals approach zero, and the two flanking gaps confine the connected component containing each such interval.")),
                    Paragraph(Text("At any bounded gap's right endpoint, choose a depth with cylinder hulls shorter than the gap. Each hull meeting the endpoint must start there because its left endpoint belongs to the set. The finite union of the remaining hulls is closed and misses the endpoint. In that neighborhood the set therefore agrees with one affine copy of E. Its gaps and nondegenerate components approach the endpoint from the right. Reflection gives the result at the left endpoint. The same argument uses the finite affine cylinders of F, which has a bounded gap between its two copies.")),
                    Paragraph(Text("The survey's gaps are all connected components of the complement. For both sets the exterior rays have finite endpoints at the least point 0 and greatest point T. The gaps and flanked intervals of E already approach 0. On (−6/5, 6/5), F agrees with its lower copy rE, so the same pattern approaches 0 in F. Reflection gives the pattern at T in both sets. IsCantorval requires compactness, a bounded gap, and a distinct bounded gap and a full nondegenerate component in every neighborhood of every finite gap endpoint."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("glab-2025-cantorval-union"),
                    ResolutionKind.Proved)))));
}

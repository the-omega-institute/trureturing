using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings;

internal sealed class DeformedJucysMurphyChargeDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Certificates/coulter2025weingarten");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The original bounded charge scan computes the maximum-anchored product-orbit bipartition of every matching component.",
        H("Maximum Anchoring of the Native Charge"),
        Blocks(
            Paragraph(Text(
                "Use the original P(k), identity matching e(k), walk and charge from the "
                + "Coulter–Do operator module. Write r = matchingPerm(p) * matchingPerm(e(k)); "
                + "SameCycle(r,y,c) means that y and c lie in the same full integer-power orbit, "
                + "including singleton orbits. Component(p,x,y) uses both matching colours. "
                + "Decide converts a proposition to its Boolean truth value. Labels are "
                + "0 through 2k-1, preserving their order from the paper's 1 through 2k.")),
            Describe.Lean(DescribeId.Create("native-maximum-characterization"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyCharge.charge_maximum_characterization"),
                H("The Component Maximum Fixes Every Native Charge"),
                StatementSource.FromAuthor(Characterization()), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Choose the largest vertex c of the actual component of x. For any starting "
                    + "vertex y in that component, the bounded native walk reaches c. During the "
                    + "native fold, the retained label is a visited vertex, its Boolean records whether "
                    + "the retained vertex lies in the product orbit of y, and its label bounds "
                    + "every label scanned so far. Completeness forces the final retained label "
                    + "to be c. The retained Boolean is therefore true precisely when y and c "
                    + "are in the same product orbit. In particular the maximum has positive "
                    + "charge. The two-orbit split identifies these two orbits with the "
                    + "two alternating colours even when the two matchings share an edge."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The charge algorithm and its scan bound are unchanged. This theorem concerns "
                + "the original charge on the output matching, as required by Definition 4.1 "
                + "and Definition 5.1 of Coulter and Do, arXiv:2506.04002v1. It is a native "
                + "charge bridge, not a theorem about the refined CJT operators. It does not "
                + "supply the cut-size multiplicities, coset-type partition, preservation of "
                + "coset-type sums or the normalized Laplace–Beltrami identity.")))));

    private static Formula Bind(FormulaQuantifier q, string name, Formula domain, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(name), domain, body);
    private static Formula All(string name, Formula domain, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, domain, body);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Characterization()
    {
        var k = F.Id("k"); var p = F.Id("p"); var x = F.Id("x");
        var y = F.Id("y"); var c = F.Id("c");
        var vertex = Call("Fin", Multiply(Num(2), k));
        var compY = Call("Component", p, x, y);
        var rotation = Multiply(Call("matchingPerm", p), Call("matchingPerm", Call("e", k)));
        var max = All("y", vertex, Imp(compY,
            new Formula.Relation(Call("val", y), FormulaRelationOperator.LessThanOrEqual,
                Call("val", c))));
        var charges = All("y", vertex, Imp(compY, Equal(Call("charge", p, y),
            Call("Decide", Call("SameCycle", rotation, y, c)))));
        return Disp(All("k", F.Id("Nat"), All("p", Call("P", k), All("x", vertex,
            Bind(FormulaQuantifier.Exists, "c", vertex,
                And(Call("Component", p, x, c), And(max, charges)))))));
    }
}

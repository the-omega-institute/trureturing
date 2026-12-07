using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class TraceOneCyclicDifferenceSetDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cyclic exponent equivalence transports the relative trace-one set and identifies its forbidden subgroup by the norm.",
        H("Cyclic relative trace-one difference sets"),
        Blocks(
            Node("step", "The forbidden step", DescribeRole.Definition,
                "For finite fields E/F with the specified algebra map, put "
                + "M=(card(E)-1)/(card(F)-1), using natural division. If q=card(F) "
                + "and m is the relative dimension, then card(E)=q^m."),
            Node("cyclicSet", "One fixed exponent coordinate", DescribeRole.Definition,
                "Let e be a multiplicative equivalence from Multiplicative(ZMod N) "
                + "to E multiplicative units. Define R in ZMod N by requiring the "
                + "relative trace of e(i) to equal one. The upstream cyclic-group "
                + "equivalence can be chosen from a generator of the finite-field "
                + "unit group, with N=card(E)-1. All statements use this same e and R."),
            Node("differenceFiber", "Ordered cyclic differences", DescribeRole.Definition,
                "For s in ZMod N the fibre consists of ordered pairs (i,j) in R x R "
                + "with i-j=s. The exponent equivalence sends this difference to "
                + "e(i)/e(j), preserving the order of both coordinates."),
            Node("forbidden_iff", "The actual forbidden subgroup", DescribeRole.Theorem,
                "For every i in ZMod N, e(i) lies in the embedded base field if and "
                + "only if i=M*j for some j in ZMod N. The finite-field norm satisfies "
                + "algebraMap(norm(y))=y^M and is surjective on units. Thus the "
                + "embedded base units are exactly the M-th powers of extension "
                + "units. Transporting powers through e gives precisely the stated "
                + "multiples, rather than merely comparing subgroup cardinalities."),
            Node("card_differenceFiber", "Every cyclic difference multiplicity", DescribeRole.Theorem,
                "Write q=card(F) and m=dim_F(E). The ordered difference count in "
                + "the same R is q^(m-1) at s=0, zero at every nonzero multiple of M, "
                + "and q^(m-2) elsewhere. This follows from an equivalence of the "
                + "ordered difference fibre with the relative trace-one ratio fibre. "
                + "There is no restriction on characteristic and no lower bound on m. "
                + "For m=1 the off-base branch is empty; the usual nondegenerate "
                + "relative difference-set terminology applies when m>=2."),
            Node("card_cyclicSet", "Size of the transported trace-one set", DescribeRole.Theorem,
                "The set R has exactly q^(m-1) elements. The equivalence is the "
                + "restriction of the same exponent equivalence to trace-one elements."),
            Node("reduction_injOn", "Reduction separates trace-one exponents", DescribeRole.Theorem,
                "For a divisor M of N equal to the norm step, reduction from ZMod N "
                + "to ZMod M is injective on R. Its kernel is exactly the multiples "
                + "of M: this follows by lifting an element to an integer and applying "
                + "the integer divisibility criterion for zero in ZMod M. Two distinct "
                + "members of R with the same reduction would therefore produce a "
                + "nonzero forbidden difference, contradicting its zero multiplicity."),
            Node("step_dvd", "The forbidden step divides the exponent modulus", DescribeRole.Theorem,
                "The norm on units is surjective, so card(F)-1 divides card(E)-1. "
                + "The given cyclic equivalence identifies N with card(E)-1. Natural "
                + "division therefore gives M dividing N."),
            Node("card_forbidden", "Order of the forbidden subgroup", DescribeRole.Theorem,
                "The subgroup of M-multiples in ZMod N has card(F)-1 elements. "
                + "Its image under e is exactly the image of the injective unit map "
                + "from F to E, giving an equivalence with the actual base units."),
            Node("jointFiber", "Both quotient coordinates of one difference", DescribeRole.Definition,
                "Given an additive equivalence c from ZMod N to A x B, jointFiber(s,t) "
                + "consists of ordered pairs in R whose difference maps to (s,t)."),
            Node("projectionFiber", "The first quotient coordinate", DescribeRole.Definition,
                "For the same equivalence c, projectionFiber(s) consists of ordered "
                + "pairs in R for which the first coordinate of c(i-j) equals s."),
            Node("card_jointFiber", "Joint coordinates have a unique cyclic lift", DescribeRole.Theorem,
                "The joint fibre at (s,t) has exactly the original difference count "
                + "at c inverse applied to (s,t). This retains both coordinates of "
                + "the same ordered pair and uses injectivity of c."),
            Node("card_projectionFiber", "Forgetting the second coordinate", DescribeRole.Theorem,
                "Assume B is finite and every lift c inverse of (s,t), for every t "
                + "in B, lies outside the subgroup of M-multiples. The number of "
                + "ordered pairs with first difference coordinate s is then "
                + "card(B)*q^(m-2). An equivalence partitions this fibre by the "
                + "actual second difference coordinate, and each joint fibre has "
                + "the same off-base multiplicity. Separate attainability claims "
                + "are never combined as though they came from one pair."),
            Paragraph(Text("For the concrete application take F=GaloisField 2 4 and "
                + "E=FiniteField.Extension F 2 2 with its supplied algebra structure. "
                + "The existing Extension cardinality and dimension theorems give "
                + "q=16, m=2, card(E)=256, N=255 and M=17. Choose one generator of "
                + "E units and its exponent equivalence e; R is the same trace-one "
                + "set throughout. It has 16 elements, its forbidden subgroup has "
                + "15 elements, and its ordered differences have multiplicities "
                + "16, 0 and 1 in the three cases. The relative trace of one is "
                + "zero because the characteristic is two and the relative degree "
                + "is two; surjectivity still follows from separability.")),
            Paragraph(Text("Let rho, pi and theta be reduction from ZMod 255 to "
                + "ZMod 17, ZMod 85 and ZMod 3 respectively, and let alpha reduce "
                + "ZMod 85 to ZMod 17. Then rho=alpha composed with pi. Reduction "
                + "rho is injective on R, hence pi is also injective there. The "
                + "Chinese remainder equivalence identifies ZMod 255 with "
                + "ZMod 85 x ZMod 3 by the joint map (pi,theta). For s in ZMod 85 "
                + "with alpha(s) nonzero, every joint lift of (s,t) lies off the "
                + "forbidden subgroup. Each prescribed joint difference (s,t) "
                + "has exactly one ordered R-pair, and prescribing only s gives "
                + "exactly three. Theta does not factor through pi on the full "
                + "cyclic group: 0 and 85 have the same pi-image and different "
                + "theta-images. These conclusions supply this relative difference "
                + "interface and do not construct a set of order 765 or resolve "
                + "a multiplier conjecture.")))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role, string prose) =>
        Describe.Lean(
            DescribeId.Create("cyclic-trace-one-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

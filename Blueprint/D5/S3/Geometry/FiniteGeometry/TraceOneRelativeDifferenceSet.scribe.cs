using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class TraceOneRelativeDifferenceSetDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative trace-one sets have exact affine fibre and ordered ratio counts over every finite field extension.",
        H("Relative trace-one sets"),
        Blocks(
            Node("jointTrace", "The joint trace map", DescribeRole.Definition,
                "Let F and E be finite fields with a specified F-algebra structure on E. "
                + "Write T for the relative trace from E to F, q for the cardinality of F, "
                + "and m for the F-dimension of E. For a in E, jointTrace(a) sends y to "
                + "the ordered pair (T(y), T(a*y)). This is an F-linear map to F x F."),
            Node("traceOne", "The same trace-one unit set", DescribeRole.Definition,
                "The set R consists of units x of E for which T(x)=1. Its ambient group "
                + "is E multiplicative units. A field element with trace one is nonzero, "
                + "so the unit condition removes no trace-one element."),
            Node("ratioFiber", "Ordered ratios", DescribeRole.Definition,
                "For g in E multiplicative units, ratioFiber(g) consists of ordered pairs "
                + "(x,y) of units such that x and y both belong to R and x/y=g. The order "
                + "of the pair and the orientation x/y are fixed."),
            Node("jointTrace_surjective", "Independent relative trace forms", DescribeRole.Theorem,
                "For every a outside the image of the specified algebra map F to E, "
                + "jointTrace(a) is surjective. Finite fields are perfect, so the trace "
                + "pairing is nondegenerate. Choose t with T(t)=1 using trace surjectivity. "
                + "If y mapped to T(a*y) vanished on ker(T), then applying it to "
                + "y-T(y)*t would give T(a*y)=T(y)*T(a*t) for every y. Nondegeneracy "
                + "would force a to be the image of T(a*t), a contradiction. Thus there "
                + "is v with T(v)=0 and T(a*v) nonzero. The element "
                + "u*t + ((w-u*T(a*t))/T(a*v))*v maps to every prescribed (u,w)."),
            Node("card_jointTrace_fiber", "Every affine joint fibre", DescribeRole.Theorem,
                "For every a in E and every u,v in F, the number of y in E with "
                + "T(y)=u and T(a*y)=v is q^(m-2) if a is outside the base-field image. "
                + "If a is the image of c in F, the count is q^(m-1) when v=c*u and "
                + "zero otherwise. The scalar c is unique because the algebra map is "
                + "injective. These fibres are in E, including zero: imposing units "
                + "at target (0,0) would change the count. For a surjective linear map, "
                + "the existing affine-fibre equivalence identifies every fibre with "
                + "its kernel. Rank-nullity and finite vector-space cardinality give "
                + "the exponents m-1 and m-2."),
            Node("card_traceOne", "Cardinality of trace one", DescribeRole.Theorem,
                "The actual unit set R has q^(m-1) elements. The equivalence from "
                + "trace-one units to the affine fibre T(y)=1 is given by the unit value "
                + "map, with inverse the unit associated to a nonzero field element."),
            Node("card_ratioFiber", "All ordered ratio multiplicities", DescribeRole.Theorem,
                "For every unit g of E, the ordered ratio count is q^(m-1) at g=1, "
                + "zero at a nonidentity g in the embedded base field, and q^(m-2) "
                + "outside that field. The equivalence sends a pair (x,y) with x/y=g "
                + "to y in the joint fibre at (1,1), and sends y back to (g*y,y). "
                + "Every statement includes characteristic dividing m; no argument "
                + "uses T(1) nonzero. There is no lower bound m>=2 in these statements. "
                + "When m=1 the trace is the identity under the algebra equivalence, "
                + "R is the singleton consisting of one, and the off-base case is empty. "
                + "For m>=2 these are the classical relative difference-set parameters "
                + "with forbidden group F multiplicative units; no novelty claim is made."))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role, string prose) =>
        Describe.Lean(
            DescribeId.Create("relative-trace-one-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

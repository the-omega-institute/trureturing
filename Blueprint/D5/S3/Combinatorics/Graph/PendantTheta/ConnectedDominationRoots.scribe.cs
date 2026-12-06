using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PendantTheta;

internal sealed class ConnectedDominationRootsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Zeros/shao2026roots");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pendant theta root limits have an exact locus and an explicit nonreal arc.",
        H("Connected domination roots of pendant theta graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pendant-theta-evaluation"), DeclarationHandle.Create(Module + ".connectedDominationEval"),
                H("Evaluation on actual vertex subsets"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The graph T_n has two terminals joined by n internally disjoint length-three paths. Each terminal has one private pendant leaf. The evaluation D_c(T_n,z) sums z to the power of the subset cardinality over the full vertex powerset filtered by induced connectivity and domination. Each selected subset must induce a nonempty connected graph, and every vertex outside the subset must have a neighbour in it. Each qualifying subset contributes once."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("pendant-theta-root-limit"), DeclarationHandle.Create(Module + ".IsRootLimit"),
                H("Finite root limits"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A complex point w is a finite root limit if there are strictly increasing positive natural indices n_k and complex roots z_k converging to w with D_c(T_{n_k},z_k) = 0 for every k."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("pendant-theta-root-limit-locus"), DeclarationHandle.Create(Module + ".result"),
                H("Exact locus and an explicit arc"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every positive integer n and every complex z,"), Math(Evaluation()), Text(". The connected domination characterization requires both terminals and at least one pair of internal vertices from the same path. The terminal choices contribute z squared and the two optional leaves contribute (1+z) squared. The difference counts all internal path selections minus those containing no complete internal pair.")),
                    Paragraph(Text("The finite root limits are exactly the point -1 and the locus"), Math(Locus()), Text(". The evaluation identity transfers each zero between the actual graph sum and the difference-of-powers formula at the same index. Applying the root-limit equivalence for the formula in both directions preserves the indices, the roots and convergence.")),
                    Paragraph(Text("On the real interval [0,1/2], the arc is"), Math(Arc()), Text(". Its two radicands are positive on the interval, and the real coordinate recovers the parameter. The arc is continuous and injective, every point on it is a finite graph root limit with positive imaginary part and |1+z| > 1, and the interval has an interior point.")),
                    Paragraph(Text("For p ≠ 1, Dod's Lemma 6.57 converts the vertex-subset polynomial to connected domination reliability by substituting z = p/(1−p) and multiplying by (1−p) to the power 2n+4. The resulting polynomial is p²[1−(1−p²)ⁿ], with value 1 at p = 1. https://d-nb.info/1220912212/34")),
                    Paragraph(Text("Brown and DeGagné's equation (1) gives the factor 1−(1−p²)ⁿ as the two-terminal edge reliability of n internally disjoint length-two paths. Fixing the path length at two in the root-of-unity calculation in their proof of Theorem 3.1 gives the limit curve |1−p²| = 1. At z ≠ −1, the inverse substitution p = z/(1+z) gives 1−p² = (1+2z)/(1+z)² and pulls that curve back to the locus above. The isolated root −1 comes from the factor (1+z)² in the vertex-subset polynomial. https://arxiv.org/abs/2006.09908v1")),
                    Paragraph(Text("The pendant theta vertex subsets realize this curve for connected domination and answer the limit-curve clause of Shao and Zhao, Section 5.2, Open Problem 4. Priority for the connected-domination construction remains unverified."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("shao-zhao-connected-domination-limit-curve"), ResolutionKind.Proved)))));

    private static Formula Paren(Formula formula) => Seq(Open, formula, Close);
    private static Formula Power(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Modulus(Formula value) => Seq(Lvert, value, Rvert);
    private static Formula Radical(Formula value) => Seq(Sqrt, Grp(value));

    private static Formula Evaluation()
    {
        Formula n = F.Id("n"), z = F.Id("z");
        Formula graph = new Formula.Subscript(F.Id("T"), n);
        Formula polynomial = new Formula.Apply(new Formula.Subscript(F.Id("D"), F.Id("c")), [graph, z]);
        Formula onePlusZ = Paren(Seq(D(1), Plus, z));
        Formula onePlusTwoZ = Paren(Seq(D(1), Plus, D(2), z));
        return Seq(polynomial, Eq, Power(z, D(2)), Power(onePlusZ, D(2)),
            Paren(Seq(Power(onePlusZ, Seq(D(2), n)), Minus, Power(onePlusTwoZ, n))));
    }

    private static Formula Locus()
    {
        Formula z = F.Id("z");
        return Seq(Power(Modulus(Seq(D(1), Plus, z)), D(2)), Eq,
            Modulus(Seq(D(1), Plus, D(2), z)));
    }

    private static Formula Arc()
    {
        Formula t = F.Id("t");
        Formula imaginary = Radical(Seq(D(2), Minus, Power(t, D(2)), Plus,
            Radical(Seq(D(5), Minus, D(4), t))));
        return Seq(t, Sp, Mapsto, Sp, t, Minus, D(1), Plus, F.Id("i"), imaginary);
    }
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.CyclicSeamGrid;

internal sealed class MonodromyDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/CyclicSeamGrid/Monodromy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One full traversal of a cyclic row coordinate recovers the seam action.",
        H("Monodromy of a cyclic seam grid"),
        Blocks(
            Paragraph(Text("Let X be any type and n a natural number. A point is a pair in X times Fin(n+1). The map step(s) advances the row by one, applying the map s from X to X only on the transition from row n to row zero. The seam map may be arbitrary.")),
            Describe.Lean(DescribeId.Create("cyclic-seam-full-height"),
                DeclarationHandle.Create(Owner + "iterate_height"),
                H("One full traversal applies the seam exactly once"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every starting point (x,k), the (n+1)-fold iterate of step(s) equals (s(x),k). From row zero, the first n steps advance without a seam crossing and the next step applies s. Every other starting row is reached from zero without crossing the seam. Commuting the two powers of the same map transports the equality to that row. This also covers height one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclic-seam-reflected-order"),
                DeclarationHandle.Create(Owner + "reflection_order"),
                H("Reflection reverses the horizontal shift and detects order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take X to be the residue ring modulo m, with m greater than two, and let R be the full-height return for the seam s(u)=-u. Write H(u,k)=(u+1,k). At every point p=(u,k), R(H(R(p)))=(u-1,k) and R(H(p)) differs from H(R(p)). Equality of the two orders would force 2=0 in the residue ring, impossible because m exceeds two. Applying the full-height result twice gives R squared equal to identity. For the identity seam the return is identity and commutes with H."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclic-seam-period-counts"),
                DeclarationHandle.Create(Owner + "return_period_counts"),
                H("The row coordinate multiplies the seam period counts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite type X with decidable equality, the number of fixed points of the full-height return is the number of fixed points of the seam times n+1. The same equality holds for points of exact period two, meaning points moved by the seam but fixed by its square. Both counting identities follow by identifying the relevant sets of grid points with Cartesian products of horizontal period sets and all rows. For negation modulo four the horizontal fixed residues are zero and two, and the exact period-two residues are one and three, giving eight points of each kind at height four."))),
                DescribeRole.Theorem),
            Paragraph(Text("The statements describe finite-coordinate transport when X is finite and also apply to an arbitrary fiber X. Realizing a grid as a topological surface requires additional geometric information.")))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class FinitePronyMomentCollisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can a full-rank Hankel section recover the poles of a positive scalar response?",
        H("Disjoint pole families with a common scalar moment prefix"),
        Blocks(Describe.Lean(DescribeId.Create("equal-order-moment-collision"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/GoldenTomography/FinitePronyMomentCollision.finite_prony_moment_collision"),
            H("Equal-order collisions one moment below the recurrence window"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("For every natural m, put n = 2m + 1. Choose a positive rational "
                    + "step h with nh < 1. Two probability families on disjoint rational supports "
                    + "in [0, 1) have m + 1 distinct poles each, with strictly positive weights. "
                    + "Their scalar moments agree through degree n − 1. At degree n the second "
                    + "family's moment exceeds the first by n factorial times h to the "
                    + "power n, divided by 2 to the power n − 1.")),
                Paragraph(Text("Assign the binomial coefficient at index j to the node jh. "
                    + "The odd and even indices each carry half the total binomial mass. "
                    + "Normalize each half to one. Subtracting the even moment from the odd "
                    + "moment gives the order-n forward difference of the degree-k monomial "
                    + "at zero, scaled by h to the power k and by the reciprocal parity mass. "
                    + "The difference vanishes below degree n and equals n factorial at degree n "
                    + "before scaling.")),
                Paragraph(Text("The common prefix determines the full (m + 1)-by-(m + 1) "
                    + "Hankel section. Its rank is m + 1 by the finite Prony rank theorem. "
                    + "The monic recurrence window can use degree n, precisely the first degree "
                    + "that separates these two families. The construction concerns the scalar "
                    + "moment model in Omega Unification, Chapter 14. "
                    + "The coupled Schur model also requires its block inequalities."))),
            DescribeRole.Theorem)),
        []));
}

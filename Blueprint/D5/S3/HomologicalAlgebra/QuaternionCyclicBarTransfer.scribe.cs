using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HomologicalAlgebra;

internal sealed class QuaternionCyclicBarTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An integral bar relation transfers cyclic evaluation to the doubled quaternion cohomology class.",
        H("Cyclic evaluation and the doubled quaternion class"),
        Blocks(
            Node("quaternion-integral-bar-transfer", "boundary4_transferCertificate",
                "An integral boundary with thirty-three terms",
                "Let i = a and j = x in Mathlib's QuaternionGroup 2, and let Xi be the nine-term " +
                "unnormalized cycle of BarnesWallQ8CohomologyDetector. The explicit integral " +
                "four-chain transferCertificate has boundary twice Xi minus the cyclic chain " +
                "whose four triples are (i, i raised to r, i), for r from zero through three. " +
                "The certificate retains degenerate terms, so it is a relation in the " +
                "unnormalized integral bar complex."),
            Node("quaternion-doubled-cycle-evaluation", "doubled_Xi_evaluation",
                "Every additive cocycle obeys the transfer identity",
                "For every additive commutative group M and every function f from Q8 cubed to M " +
                "satisfying f(b,c,d) - f(ab,c,d) + f(a,bc,d) - f(a,b,cd) + f(a,b,c) = 0 " +
                "for all a,b,c,d, twice the integral pairing of f with Xi equals the sum " +
                "of f(i, i raised to r, i) for r from zero through three. No normalization " +
                "condition on f and no torsion assumption on M is required."),
            Node("quaternion-doubled-coboundary-obstruction", "doubled_not_coboundary",
                "A nonzero cyclic evaluation obstructs coboundaries",
                "For every M and f as above, if the cyclic sum is nonzero, then for every " +
                "two-cochain beta on Q8 with values in M, its trivial-coefficient " +
                "inhomogeneous coboundary differs from twice f."),
            Node("quaternion-doubled-cohomology-detection", "doubled_class_ne_zero",
                "Nonvanishing in Mathlib's group cohomology",
                "Under the same hypotheses, twice cocycleClass f is nonzero in the third " +
                "group cohomology of the trivial integer representation on M. The proof " +
                "uses Mathlib's homology projection and its criterion for a zero class " +
                "to obtain a coboundary, contradicting the cyclic evaluation. " +
                "These are repository derivations using a standard bar differential; " +
                "they do not establish a nonzero cyclic evaluation for a physical " +
                "Barnes–Wall anomaly, or identify that anomaly with the candidate in " +
                "Keller, Roberts and Roberts, arXiv:2411.13646v2, Conjecture 5.2."))));

    private static DocumentBlock Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}

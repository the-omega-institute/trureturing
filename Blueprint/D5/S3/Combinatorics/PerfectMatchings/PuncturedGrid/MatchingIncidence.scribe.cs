using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid;

internal sealed class MatchingIncidenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The switch-vector kernels agree with the restricted grid spaces, and dual nullity zero controls both square "
        + "incidence matrices.",
        H("Incidence and nullity for primal and dual assignments"),
        Blocks(
            Node("h-primal", "Primal switch kernel and even edges", "hPrimal",
                "For every square label set S at z and every supported primal reference on the complementary "
                + "labels, there exists an equivalence from the kernel of its binary incidence map with "
                + "primalAlternate to EvenEdgesOn on the complement of S. The kernel coordinates are the "
                + "coefficients of the corresponding primal edge labels.",
                DescribeRole.Theorem),
            Node("h-dual", "Dual switch kernel and grounded potentials", "hDual",
                "For every square label set S at z and every supported dual reference on S, there exists an "
                + "equivalence from the kernel of its binary incidence map with dualAlternate to "
                + "HoleFacePotentialKernel S z. The square endpoint matrix and its transpose have kernels of "
                + "the same dimension. Extending a right-kernel vector by zero at the hole identifies that "
                + "kernel with the grounded potential space.",
                DescribeRole.Theorem),
            Node("h-dual-det", "Dual nullity zero and an invertible binary minor", "hDualDet",
                "For every square label set S and bijective enumerations of its labels and the remaining faces "
                + "by the finite face index type, dualNullity S is zero exactly when the determinant of the "
                + "entrywise reduction of GroundedGram's groundedMinor modulo two is nonzero.",
                DescribeRole.Theorem),
            Node("h-primal-constant", "Dual nullity zero forces a constant primal kernel", "hPrimalConstant",
                "For a square label set S, take any bijective row and face enumerations for the dual minor and "
                + "any bijection from the primal vertices to the complementary labels for the primal matrix. If "
                + "dualNullity S is zero, every binary vector killed by that primal matrix takes the same value "
                + "at all primal vertices. The nonzero determinant gives a supported dual bijection "
                + "by dualSupported_of_det. Equality of the transpose kernel dimensions then transfers "
                + "the primal nullity to the right kernel.",
                DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

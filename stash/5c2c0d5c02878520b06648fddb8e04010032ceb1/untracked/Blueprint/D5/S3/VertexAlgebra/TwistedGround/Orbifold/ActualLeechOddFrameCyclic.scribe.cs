using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class ActualLeechOddFrameCyclicDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual odd Leech twisted sector is a finite internal direct sum of irreducible "
        + "cyclic representations for the modes of the signed Ising frame.",
        H("Irreducible Cyclic Representations of the Odd Leech Sector"),
        Blocks(
            Entry("odd-cyclic-span", "cyclicSpan", "Cyclic span",
                "Take the complex span of all negative-axis words on one seed, including the empty word.",
                DescribeRole.Definition),
            Entry("odd-cyclic-mode-stability", "oddMode_mem_cyclicSpan", "Stability under all axis modes",
                "For a joint highest seed, commute each mode past the first letter of a negative word. "
                + "Modes on distinct axes commute, and the same-axis Virasoro commutator reduces "
                + "to a mode on the shorter word and a scalar term."),
            Entry("odd-cyclic-restricted-mode", "cyclicMode", "Restricted axis modes",
                "Restrict each signed-axis mode to the stable cyclic span.",
                DescribeRole.Definition),
            Entry("odd-cyclic-seed-line", "highest_mem_seedLine", "Highest vectors in a cyclic span",
                "The tensor Hermitian adjoints make a highest vector orthogonal to every nonempty "
                + "negative word. Subtract its component along the seed to obtain a vector "
                + "orthogonal to the entire cyclic span, which vanishes by positivity."),
            Entry("odd-cyclic-irreducibility", "cyclic_irreducible", "Irreducibility",
                "An invariant nonzero subspace contains a nonzero vector of lowest physical grade. "
                + "Positive modes annihilate this vector, so the subspace contains the seed line. "
                + "Invariance under negative modes gives the entire cyclic span."),
            Entry("odd-cyclic-orthogonality", "cyclicSpans_orthogonal", "Orthogonal cyclic spans",
                "For orthogonal highest seeds with the second seed a joint zero-mode eigenvector, "
                + "move negative modes across the Hermitian form as positive modes. Stability of "
                + "the second cyclic span reduces every pairing to the orthogonal seed case."),
            Entry("odd-finite-cyclic-decomposition", "exists_finite_primary_cyclic_decomposition",
                "Finite internal direct sum",
                "Use the finite basis of joint primaries in grades 0 through 45. The corresponding "
                + "cyclic spans generate the carrier. If a summand met the sum of the others "
                + "nontrivially, irreducibility would put its seed in that sum. The highest vectors "
                + "in that sum lie in the span of its seeds, contradicting linear independence."))));

    private static DocumentBlock Entry(string id, string declaration, string heading, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

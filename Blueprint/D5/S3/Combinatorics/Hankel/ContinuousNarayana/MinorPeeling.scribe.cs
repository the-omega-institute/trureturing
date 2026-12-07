using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hankel.ContinuousNarayana;

internal sealed class MinorPeelingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling";
    private static readonly LibraryNoteRef Zeng = LibraryNoteRef.Create("D5/L/Algebra/zeng2026continuous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Increasing row and column selections give an exact recursion for oriented Jacobi minors.",
        H("Peeling tridiagonal Jacobi minors"),
        Blocks(
            Definition("jacobiEntry", "Jacobi entries",
                "For natural row i and column j the entry is 1 + X at i = j, 1 at j = i + 1, X·C(b(i)) at i = j + 1, and zero otherwise. C embeds a real scalar as a constant polynomial. Edge h joins h − 1 and h, so the lower entry uses the larger endpoint i. This is the orientation in Zeng's equation (2.7).",
                AssessedProvenance.FromLiterature(Zeng)),
            Definition("jacobiMinor", "Oriented finite minor",
                "Take the determinant of the submatrix on rows R and columns S, each an increasing embedding from Fin k into the natural numbers. The selected order is the increasing order and the size-zero determinant is one."),
            Definition("intervalIndices", "Consecutive index selection",
                "The embedding from Fin n sends i to s + i.val, enumerating the half-open vertex interval [s, s + n)."),
            Definition("jacobiContinuant", "Continuant from the left endpoint",
                "Write J(s,n) for the continuant with fixed weights b. Then J(s,0) = 1, J(s,1) = 1 + X, and J(s,n + 2) = (1 + X)·J(s + 1,n + 1) − X·C(b(s + 1))·J(s + 2,n)."),
            Theorem("jacobiMinor_interval", "Consecutive principal minor",
                "Using intervalIndices(s,n) for both selections gives J(s,n) for every s and n. The adjacent transposition in the expansion contributes the minus sign in the continuant recurrence."),
            Theorem("jacobiMinor_peel_upper", "Forced upper entry",
                "Let x = R(0) and y = S(0) for selections of size k + 1. If x < y and y = x + 1, the minor is the minor on the two tails formed by removing the first row and column. If x < y and y > x + 1, it is zero. The surviving entry is 1 and its (0,0) cofactor has positive sign."),
            Theorem("jacobiMinor_peel_lower", "Forced lower entry",
                "With the same x and y, suppose y < x. If x = y + 1, the minor is X·C(b(x)) times the minor on the two tails. If x > y + 1, it is zero. The lower edge factor uses row x and its (0,0) cofactor has positive sign."),
            Theorem("jacobiMinor_peel_interval", "Common initial interval",
                "Suppose q + m = k and the first q values of both selections are s, …, s + q − 1. If every row in the suffix exceeds s + q, or every column in the suffix exceeds s + q, one off-diagonal block vanishes. The minor is J(s,q) times the minor of the remaining size-m selections, with their original order. The gap condition also holds when m is zero."),
            Definition("commonInitialLength", "Length of the common initial interval",
                "Take the smallest q such that q = k or at position q at least one selection differs from s + q. This includes the value zero when the first positions fail to match s."),
            Definition("jacobiPeel", "Recursive evaluation of a minor",
                "The value at size zero is one. At nonzero size use the forced upper or lower branch when x and y differ, including the zero gap branches. When x = y, take the maximal common initial interval at x, multiply by its continuant, and recurse on the two suffixes. The common interval has positive length in this branch."),
            Theorem("jacobiMinor_eq_peel", "Exact peeling for every selection",
                "For any real edge weights and every size k, the oriented determinant equals jacobiPeel. The forced-entry and common-interval formulas apply recursively on strictly smaller selections."))));

    private static DocumentBlock Definition(string declaration, string title, string statement,
        AssessedProvenance? provenance = null) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Definition, provenance);

    private static DocumentBlock Theorem(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Theorem, null);

    private static DocumentBlock DescribeDeclaration(string declaration, string title, string statement,
        DescribeRole role, AssessedProvenance? provenance) =>
        Describe.Lean(DescribeId.Create("continuous-narayana-minor-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration), H(title), StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(Zeng), Blocks(Paragraph(Text(statement))), role);
}

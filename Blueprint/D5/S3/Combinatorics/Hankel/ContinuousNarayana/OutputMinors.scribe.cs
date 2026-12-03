using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hankel.ContinuousNarayana;

internal sealed class OutputMinorsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors";
    private static readonly LibraryNoteRef Zeng = LibraryNoteRef.Create("D5/L/Algebra/zeng2026continuous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Finite Jacobi output matrices factor into shifted bordered matrices, with minors given by a sum over chains of subsets.",
            "symbolic-output-minor-identity"),
        H("Finite Jacobi output matrices and their minors"),
        Blocks(
            Paragraph(Text("Write O_M[a,h] = (J_{M+1}^a)[0,h], where J_{M+1} is the Jacobi matrix on vertices 0,…,M. All identities in this chapter allow arbitrary real edge weights b.")),
            Definition("borderedEntry", "The bordered entries",
                "Border row 0 is the unit row at column 0. At every natural row i > 0, use Jacobi row i − 1 at the original column j. The diagonal entry of that Jacobi row is 1 + X, its upper entry is 1, and its lower entry is X·C(b(i − 1)), where C is the constant-polynomial embedding."),
            Definition("borderedMatrix", "Finite bordered matrix",
                "The matrix T_n restricts the bordered entries to rows and columns 0,…,n + 1. The rows below the border are Jacobi rows 0,…,n."),
            Definition("prependIdentity", "Adjoin a leading identity entry",
                "Send A to the block diagonal matrix diag(1,A) of dimension one greater. The map preserves matrix multiplication and the identity."),
            SourceTheorem("outputMatrix_succ", "The output transfer",
                "For every natural n, O_{n+1} = diag(1,O_n)·T_n. This is the finite output transfer of Zeng's Proposition 2.4. In the new last height the previous output row is zero because it takes at least one upward step per height."),
            Definition("shiftedBordered", "Factor at position p",
                "For 0 ≤ p < M, the factor B_p on vertices 0,…,M is diag(I_{M−p−1},T_p), with zero mixed blocks."),
            Theorem("outputMatrix_eq_prod_shiftedBordered", "Ordered factorization of the output matrix",
                "For every natural M, O_M is the product of B_p in order p = 0,…,M − 1. At M = 0 the empty product is the one-by-one identity."),
            Definition("matrixMinor", "Minor of increasing selections",
                "For a square real polynomial matrix indexed by Fin d, take the determinant on the specified increasing row and column embeddings from Fin k. This includes k = 0."),
            Definition("MinorIndex", "Finite subset of given size",
                "A minor index of type MinorIndex(d,k) is a k-element subset of Fin d."),
            Definition("embedding", "Increasing subset enumeration",
                "MinorIndex.embedding enumerates the k-element subset in increasing order as an embedding Fin k into Fin d."),
            Definition("chainTerm", "Product along one chain",
                "For n + 1 factors B_0,…,B_n and endpoints S_0 = I, S_{n+1} = J, choose n intermediate k-element subsets S_1,…,S_n of Fin d. The chain term is the product of the minors B_p[S_p,S_{p+1}] for 0 ≤ p ≤ n, with each selection in increasing order."),
            Theorem("output_minor_zero", "Output minor at M = 0",
                "Every pair of admissible increasing embeddings into Fin 1 selects the same indices. Every corresponding minor of O_0 equals one."),
            Theorem("output_minor_eq_chain_sum", "Cauchy–Binet expansion of an output minor",
                "For M = n + 1, sum the chain term over all n independently chosen intermediate k-element subsets of {0,…,M}, with fixed endpoints I and J. " +
                "Consecutive factors use the same increasing enumeration of their shared subset. For M = 1 there is one choice of an empty intermediate sequence and the summand is the single bordered minor."))));

    private static DocumentBlock Definition(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Definition, AssessedProvenance.FromRepo(Zeng));

    private static DocumentBlock Theorem(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Theorem, AssessedProvenance.FromRepo(Zeng));

    private static DocumentBlock SourceTheorem(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Theorem, AssessedProvenance.FromLiterature(Zeng));

    private static DocumentBlock DescribeDeclaration(string declaration, string title, string statement,
        DescribeRole role, AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("continuous-narayana-output-" + declaration.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration), H(title), StatementSource.WithoutFormula(),
            provenance, Blocks(Paragraph(Text(statement))), role);
}

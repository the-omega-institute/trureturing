using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class CayleyDicksonCrossHalfRankDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonCrossHalfRank.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank of signed Cayley–Dickson cross-half basis sums over the rationals.",
        H("Cayley–Dickson Cross-Half Rank"),
        Blocks(
            Definition("cd-paired-matrix", "pairedMatrix", "Paired diagonal matrix",
                "Four coefficient functions on a finite index type I specify four diagonal blocks on I ⊕ I."),
            Definition("cd-conjugation-sign", "conjSign", "Conjugation sign",
                "The rational sign is 1 at zero and −1 at every positive index."),
            Definition("cd-recursive-sign", "sign", "Recursive multiplication sign",
                "The initial sign s(0,p,q) is 1. At level n+1, with m = 2ⁿ and c the conjugation sign, "
                + "the low-low, low-high, high-low and high-high cases are respectively s(n,p,q), "
                + "s(n,q−m,p), c(q)s(n,p−m,q), and −c(q−m)s(n,q−m,p−m)."),
            Definition("cd-half-index", "Half", "Half index", "Half(n) is Fin(2ⁿ)."),
            Definition("cd-full-index", "Index", "Full index", "Index(n) is Half(n) ⊕ Half(n)."),
            Definition("cd-numeric-index", "index", "Numeric index",
                "A lower index p has value p and an upper index p has value 2ⁿ+p."),
            Definition("cd-half-xor", "xorHalf", "XOR within a half",
                "Bitwise XOR of two elements of Half(n) lies in Half(n)."),
            Definition("cd-xor-permutation", "xorPerm", "XOR permutation", "XOR translation by any half-index is its own inverse."),
            Definition("cd-full-xor", "xorIndex", "Full XOR",
                "XOR the half indices and use the upper half exactly when the input half tags differ."),
            Theorem("cd-index-xor", "index_xor", "Numeric XOR compatibility",
                "For any two full indices a and b, index(xorIndex(a,b)) equals the numerical XOR of index(a) and index(b).",
                "Reduction modulo and division by 2ⁿ identify the low bits and the half tag in each of the four cases."),
            Definition("cd-left-basis", "leftBasis", "Basis left multiplication matrix",
                "Column p has its sole nonzero entry s(n+1,index(a),index(p)) in the row with numeric index index(a) XOR index(p)."),
            Definition("cd-left-sum", "leftSum", "Cross-half left multiplication matrix",
                "For i,j in Half(n), add the left multiplication matrices of the lower basis vector i and upper basis vector j."),
            Definition("cd-column-permutation", "colPerm", "Paired column permutation",
                "The lower column of pair p is p and the upper column is 2ⁿ+(p XOR i XOR j)."),
            Definition("cd-row-permutation", "rowPerm", "Paired row permutation",
                "The two rows of pair p are p XOR i and 2ⁿ+(p XOR j)."),
            Definition("cd-pivot", "pivot", "First diagonal coefficient", "The sign of lower i times lower p."),
            Definition("cd-upper-right", "upperRight", "Upper-right coefficient", "The sign of upper j times upper (p XOR i XOR j)."),
            Definition("cd-lower-left", "lowerLeft", "Lower-left coefficient", "The sign of upper j times lower p."),
            Definition("cd-lower-right", "lowerRight", "Second diagonal coefficient", "The sign of lower i times upper (p XOR i XOR j)."),
            Theorem("cd-paired-submatrix", "leftSum_submatrix", "Actual matrix block decomposition",
                "For every n and i,j in Half(n), the submatrix using the row and column permutations equals "
                + "the paired diagonal matrix of the four indicated coefficient functions.",
                "Numeric XOR compatibility and cancellation identify the unique contributing entry in each of the four block positions. "
                + "All off-diagonal entries in the paired coordinates vanish."),
            Theorem("cd-cross-half-rank", "leftSum_rank", "Cross-half rank formula",
                "For every n and i,j in Half(n), the rank over ℚ of leftSum(i,j) equals 2ⁿ plus the "
                + "number of p for which pivot(i,p)·lowerRight(i,j,p) differs from upperRight(i,j,p)·lowerLeft(j,p).",
                "Row and column permutations preserve rank. The recursive signs are nonzero, so the existing frozen Schur "
                + "rank theorem CycleGramSupport.rank_fromBlocks_schur applies to the invertible leading diagonal block. "
                + "Its diagonal Schur complement contributes exactly one dimension per nonzero determinant."),
            Paragraph(Text("At n=2 the finite determinant test gives rank 8 for all 16 pairs. At n=3, "
                + "the 42 pairs with distinct nonzero i,j have rank 12, and the remaining 22 have rank 16. "
                + "The vector e₄−e₁₅ is annihilated by left multiplication by e₁+e₁₀. For the rank-12 "
                + "operator, its threefold tensor product has rank 12³=1728 and kernel dimension 4096−1728=2368. "
                + "These finite applications use the actual rational matrix and ordinary tensor products.")),
            Paragraph(Text("Over a field, for a finite support S the diagonal matrix D(S) with indicator entries "
                + "has rank |S| and D(S)D(T) = D(S ∩ T); its kernel consists of vectors vanishing on S. "
                + "Supports {0,9,18,27,36,45,54,63} and {42} in dimension 64 give ranks 8 and 1 and zero product in both orders. "
                + "The rational downshift on three coordinates with entries one at (1,0) and (2,1) has successive power ranks 3,2,1,0.")),
            Paragraph(Text("For the field Q = F₂[x]/(x⁴+x+1), the relative trace to the fixed field of z ↦ z⁴ and the absolute trace to F₂ are z+z⁴ and z+z²+z⁴+z⁸, respectively. They have ranks 2 and 1 "
                + "over F₂ in the power basis. On three copies, the identity and these two maps have ranks 12,6,3 "
                + "and nullities 0,6,9; the last kernel has 512 elements.")))));

    private static DocumentBlock Definition(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}

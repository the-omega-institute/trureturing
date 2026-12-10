using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class PhylogeneticRepresentationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "A field-size bound for representing all phylogenetic maximizers.", "external-open-problem-resolution"),
        H("A field-size bound for representing all phylogenetic maximizers"),
        Blocks(
            Paragraph(Text("Grinberg and Liber, arXiv:2612.02365v1, Theorem 1.1, give a rational complete flag whose prefix-minor supports are the maximizing families. Boretsky, Algebraic Combinatorics 9 (2026), DOI 10.5802/alco.511, Theorems 1.1 and 4.11, put that flag in a totally nonnegative cell. Theorem 4.25 identifies its supports with disjoint paths in the cell network.")),
            Paragraph(Text("Boretsky's Definitions 4.22 and 4.26, Proposition 4.28, Corollary 3.9 and Lemma 4.30 give the signed path-minor expansion. Each disjoint family is determined by its vertical edges, so distinct families give distinct squarefree monomials with unit coefficients. The polynomial identity over the integers therefore gives nonzero minor polynomials for exactly the supported sets over any field, including characteristic two.")),
            Paragraph(Text("The product of the supported nonempty minor polynomials has individual degrees at most two to the power of the number of selected leaves minus one. Alon's Combinatorial Nullstellensatz (1999), Lemma 2.1, gives a common evaluation on a grid with two to that power choices per variable. This bound follows from the cited results by a paper proof. The Lean theorem below checks the same bound using recursive tree minors and Hahn residue.")),
            Describe.Lean(
                DescribeId.Create("phylogenetic-representation-minexponent"),
                DeclarationHandle.Create(Module + ".minExponent"), H("Cardinality-wise minimum exponent"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every size at most the selected-leaf count, take the minimum of the finite nonempty family of exponents at that size."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phylogenetic-representation-exists-normalized-root-minors"),
                DeclarationHandle.Create(Module + ".exists_normalized_root_minors"), H("Simultaneous normalization in the Hahn field"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The field cardinal bound supplies a single specialization preserving the exponent of every root prefix minor. The matrix is invertible. Integral echelon normalization shifts each cardinality layer by its least exponent, so normalized orders are the original exponent minus that minimum. The residue is nonzero exactly when the exponent attains the minimum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-representation-result"),
                DeclarationHandle.Create(Module + ".result"), H("An explicit bound for Question 6.2"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let n be the number of selected leaves of a finite rooted tree, possibly zero. Assume discrete concavity on every edge and take weights in an arbitrary totally ordered abelian group. Over every field with at least two to the power n elements, one square matrix has nonzero initial-row minors exactly for the subsets maximizing the original score among subsets of equal cardinality. The empty minor equals one. The proof uses the normalized minors and the score-exponent identity. Infinite fields satisfy the bound automatically. Issue #42878 (https://github.com/the-omega-institute/trureturing/issues/42878) tracks a proposed counterexample to the sharper bound of n: a fixed instance with 45 selected leaves over the field of 47 elements."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("grinberg-liber-2026-phylogenetic-field-bound"),
                    ResolutionKind.Proved)))));
}

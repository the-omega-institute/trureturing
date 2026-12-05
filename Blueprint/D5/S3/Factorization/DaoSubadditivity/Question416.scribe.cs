using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.DaoSubadditivity;

internal sealed class Question416Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In dimension two, multiplying by the maximal ideal increases the minimum " +
        "number of generators by one from the full Dao threshold onward.",
        H("Generator counts along the full Dao tail"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dao-generator-growth"),
                DeclarationHandle.Create(
                    "D5/S3/Factorization/DaoSubadditivity/Question416.spanFinrank_succ_of_daoNumber_le"),
                H("Generator growth at and after the threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/Algebra/watanabe1987mfullideals")),
                Blocks(
                    Paragraph(Text(
                        "Let R be a two-dimensional regular local ring with maximal ideal m " +
                        "and infinite residue field. Let I have radical m, and let n be any " +
                        "natural number at least the full Dao number of I. Then the minimum " +
                        "number of generators of I times m to the power n + 1 is one more " +
                        "than that of I times m to the power n.")),
                    Paragraph(Text(
                        "The full and m-full tails coincide. Write J for the shift at n. " +
                        "Choose a common general parameter x for J and Jm. For each of these " +
                        "ideals H, multiplication by x embeds R/H into R/Hm with cokernel " +
                        "R/(Hm + (x)). The natural quotient R/Hm onto R/H has kernel H/Hm. " +
                        "Subtracting the finite length of R/H identifies the length of H/Hm " +
                        "with the length of that cokernel. Nakayama's lemma identifies the " +
                        "length of H/Hm with the minimum number of generators of H.")),
                    Paragraph(Text(
                        "The images of Jm and (Jm)m in R/(x) are nonzero and are " +
                        "consecutive powers of its maximal ideal. Their quotient lengths differ " +
                        "by one. The surjective scalar map from R preserves the submodule " +
                        "lattices, so the lengths over R agree with the lengths over R/(x).")),
                    Paragraph(Text(
                        "Taking n equal to the full Dao number gives the equality in Question 4.16, " +
                        "whose setting assumes that the weakly full Dao number is at least one. " +
                        "The theorem also applies when the full Dao number is zero, including the " +
                        "step from I to I times m."))),
                DescribeRole.Theorem))));
}

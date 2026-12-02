using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class ArslanInceNiceGluingDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/NumericalSemigroups/ArslanInceNiceGluing";
    private const string Digest =
        "Nice gluing with the natural numbers preserves and reflects gamma-rectangularity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/arslanince2025completeintersection");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Gamma-rectangular Apéry sets under nice gluing"),
        Blocks(
            Paragraph(Text("Let F be a finite minimal generator family of a numerical semigroup T, "
                + "with positive generators gᵢ and distinguished least generator m. For a semigroup U "
                + "and its multiplicity d, the Apéry set Ap(U,d) consists of the elements of U "
                + "outside d+U. A representation is a natural coefficient vector and its length "
                + "is the sum of its coefficients. The exponent γᵢ is the largest h for which "
                + "hgᵢ lies in the Apéry set and the pure vector heᵢ is the unique maximal-length "
                + "representation. The box uses exponents at most γᵢ and fixes the multiplicity "
                + "coordinate at zero. Rectangularity means equality between the image of this "
                + "box and the Apéry set.")),
            Paragraph(Text("A witness w of Nice(F,p,q) consists of natural coefficients aᵢ with "
                + "p = Σᵢ aᵢgᵢ, 0 < q ≤ Σᵢ aᵢ and gcd(p,q) = 1. Here Nat includes zero. The expression glued(gens(F),p,q) lists the scaled old generators and p. The gluing S = qT+pℕ₀ "
                + "uses the minimal family (qgᵢ) together with p when q ≥ 2. When q = 1, "
                + "p belongs to T and S uses the original family F.")),
            Paragraph(Text("Arslan and İnce ask in Question 2.7 whether this gluing preserves "
                + "gamma-rectangularity when T already has that property. The forward implication "
                + "from T to S answers their question for every finite minimal generator family. "
                + "The theorem also proves the converse. The authors’ generator exclusions "
                + "can be added without changing the conclusion.")),
            Describe.Lean(
                DescribeId.Create("arslan-ince-nice-gluing-question-2-7"),
                DeclarationHandle.Create(Gid + ".question_2_7"),
                H("Nice gluing preserves and reflects gamma-rectangularity"),
                StatementSource.FromAuthor(TheoremStatement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For q ≥ 2, every value in S has a unique normal form qu+rp "
                        + "with u in T and 0 ≤ r < q. Translation by qm preserves r, so Apéry "
                        + "membership at qm corresponds to old Apéry membership at m. At a "
                        + "pure old multiple, coprimality forces the new coefficient of a "
                        + "competing vector to be kq. Expanding it replaces kq by ka and cannot "
                        + "decrease the length. If an old pure vector is uniquely maximal and "
                        + "k > 0, equality of lengths forces Σᵢ aᵢ = q, and equality of vectors "
                        + "forces all mass of a onto that old coordinate. Then p = qgᵢ "
                        + "contradicts coprimality. Lifting old vectors with new coefficient "
                        + "zero gives the reverse implication for old exponents.")),
                    Paragraph(Text("The pure exponents for p are admissible exactly for h < q. "
                        + "Below q the normal-form component in T is zero and positivity gives "
                        + "a unique representation. At or above q, replacing q copies of p "
                        + "by the scaled witness gives a distinct vector of at least the same "
                        + "length. The Apéry set and the box image therefore decompose into the "
                        + "same q residue translates of their respective old sets. The forward "
                        + "implication follows by taking the union and the converse follows "
                        + "by taking r = 0. The case q = 1 gives the identity."))),
                DescribeRole.Theorem))));

    private static Formula TheoremStatement()
    {
        var family = Id("F");
        var p = Id("p");
        var q = Id("q");
        var w = Id("w");
        var glued = Call("gluingFamily", family, w);
        var semigroup = Call("generated", Call("glued", Call("gens", family), p, q));
        var apery = Call("Ap", semigroup, Call("multiplicity", glued));
        return new Formula.BindMany(
            FormulaQuantifier.ForAll,
            [
                new(FormulaIdentifier.Create("F"), Id("GeneratorFamily")),
                new(FormulaIdentifier.Create("p"), Id("Nat")),
                new(FormulaIdentifier.Create("q"), Id("Nat")),
                new(FormulaIdentifier.Create("w"), Call("Nice", family, p, q))
            ],
            new Formula.Logic(
                Equal(apery, Call("gammaBox", glued)),
                FormulaLogicOperator.Iff,
                Call("gammaRectangular", family)));
    }
}

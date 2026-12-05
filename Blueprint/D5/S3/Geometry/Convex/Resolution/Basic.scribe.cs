using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex.Resolution;

internal sealed class BasicDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/Resolution/Basic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite base and its fibre geometries recover the affine closed sets through three closure requirements.",
        H("Resolution of an affine finite geometry"),
        Blocks(
            Paragraph(Text("The ambient point type E is an arbitrary-universe real module with an additive commutative group "
                + "structure. The label type B has its own arbitrary universe and decidable equality. A resolution "
                + "also uses decidable equality on E. Write Fᵦ for fibre(X,p,b), p[A] for the finite image, and cl "
                + "for the base closure. Cantone, Doignon, Giarlotta and Watson give the three resolution "
                + "requirements in Definition 19 and describe the resulting closure in Lemma 23. [Published paper, "
                + "pp. 8–11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=8)")),
            Paragraph(Text("The source presents fibre carriers as inverse images within X. Surjectivity on X makes each fibre "
                + "over Y nonempty. The paper realizes disjointness by taking pairwise disjoint fibre carriers also "
                + "disjoint from the base. A disjoint copy of the labels provides that convention without changing "
                + "the partition or closure conditions.")),
            Describe.Lean(DescribeId.Create("fibre"),
                DeclarationHandle.Create(Module + "fibre"),
                H("Fibre within the ground"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite X, total map p from E to B and label b ∈ B, fibre(X,p,b) consists of the x ∈ X "
                    + "with p(x) = b. The function only needs decidable equality on B and takes any point type E."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("mem-fibre"),
                DeclarationHandle.Create(Module + "mem_fibre"),
                H("Membership in a fibre"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the ambient real-module section, for all X, p, b and x, membership in fibre(X,p,b) is "
                    + "equivalent to x ∈ X and p(x) = b. The Lean theorem carries the ambient group and real-module "
                    + "instances."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution"),
                DeclarationHandle.Create(Module + "Resolution"),
                H("Resolution data"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A resolution R has a finite label ground Y and a total p from E to B with p[X] = Y, a geometry on "
                    + "Y, and a geometry on Fᵦ for every b in B. For every finite A ⊆ X, its affine closedness is "
                    + "equivalent to all three conditions. The image p[A] is base closed. For every b ∈ p[A], A ∩ Fᵦ is "
                    + "fibre closed. For every b ∈ p[A] with b ∈ cl(p[A] ∖ {b}), Fᵦ ⊆ A."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("resolution-pullback"),
                DeclarationHandle.Create(Module + "pullback"),
                H("Pullback within the ground"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each finite P in B the pullback is the set of x ∈ X with p(x) ∈ P."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("resolution-mem-pullback"),
                DeclarationHandle.Create(Module + "mem_pullback"),
                H("Membership in the pullback"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite P in B and x in E, x belongs to the pullback of P exactly when x ∈ X and p(x) ∈ "
                    + "P."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-image-subset"),
                DeclarationHandle.Create(Module + "image_subset"),
                H("Projection lands in the base"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite A ⊆ X, p[A] ⊆ Y."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-fibre-subset"),
                DeclarationHandle.Create(Module + "fibre_subset"),
                H("Every fibre lies in the ground"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every b in B, Fᵦ ⊆ X."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-image-pullback"),
                DeclarationHandle.Create(Module + "image_pullback"),
                H("Image of a pullback"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite P ⊆ Y, the image of its pullback is P."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-pullback-trace"),
                DeclarationHandle.Create(Module + "pullback_trace"),
                H("Trace on an occupied fibre"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite P in B and every b ∈ P, the intersection of the pullback of P with Fᵦ equals Fᵦ."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-pullback-closed"),
                DeclarationHandle.Create(Module + "pullback_closed"),
                H("Closed base pullback"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite base-closed P, the pullback of P is affine closed in X."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-projection-closure"),
                DeclarationHandle.Create(Module + "projection_closure"),
                H("Projection commutes with closure"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite A ⊆ X, p[close(X,A)] = cl(p[A]). One inclusion uses base closedness of the "
                    + "image. The other uses the affine-closed pullback of the base closure."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-whole-fibre-of-generated"),
                DeclarationHandle.Create(Module + "whole_fibre_of_generated"),
                H("Closure fills a newly generated fibre"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite A ⊆ X and b ∈ cl(p[A]) with b ∉ p[A], Fᵦ ⊆ close(X,A)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-with-trace"),
                DeclarationHandle.Create(Module + "withTrace"),
                H("Pullback with a selected trace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite P in B, b in B and finite D in E, withTrace(P,b,D) is the pullback of P with Fᵦ "
                    + "removed, then unioned with D."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("resolution-mem-with-trace"),
                DeclarationHandle.Create(Module + "mem_withTrace"),
                H("Membership with a selected trace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite P in B, b in B, finite D in E and x in E, x belongs exactly when either x ∈ X, "
                    + "p(x) ∈ P and p(x) ≠ b, or x ∈ D."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-with-trace-closed"),
                DeclarationHandle.Create(Module + "withTrace_closed"),
                H("Closed trace over an extreme label"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If P is base closed, b ∈ P and b ∉ cl(P ∖ {b}), and D is closed in Fᵦ and nonempty, then "
                    + "withTrace(P,b,D) is affine closed in X."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-singleton-fibre-closed"),
                DeclarationHandle.Create(Module + "singleton_fibre_closed"),
                H("Singleton traces are closed"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every a ∈ X, {a} is closed in the fibre geometry at p(a). Affine closedness of the singleton "
                    + "gives its closed trace."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-fill-closed"),
                DeclarationHandle.Create(Module + "fill_closed"),
                H("Filling an occupied fibre preserves closedness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite G ⊆ X with close(X,G) = G and every b ∈ p[G], close(X,G ∪ Fᵦ) = G ∪ Fᵦ."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-t2-of-fibre"),
                DeclarationHandle.Create(Module + "t2_of_fibre"),
                H("Every fibre satisfies the exterior extreme-point test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every b in B, T2(X,Fᵦ) holds. For a set already meeting Fᵦ, filling it after closing the "
                    + "original set cannot generate new points outside Fᵦ."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-fibre-card-lt"),
                DeclarationHandle.Create(Module + "fibre_card_lt"),
                H("Fibres are proper when the base has two points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If |Y| > 1, then for every b in B, |Fᵦ| < |X|. Surjectivity provides a point of X sent to a label "
                    + "different from b."))),
                DescribeRole.Theorem))));
}
